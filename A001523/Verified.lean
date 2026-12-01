import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Sort
import Mathlib.Data.Finite.Sum

namespace UnimodalDifference

/-- Multiplicities of parts of sizes k, k-1, ..., 1. -/
def Side : ℕ → Type
  | 0 => PUnit
  | k+1 => ℕ × Side k

def mass : (k : ℕ) → Side k → ℕ
  | 0, _ => 0
  | k+1, (c,s) => (k+1)*c + mass k s

/-- The first maximum is k+1. The left side has parts at most k,
and the right side has parts at most k+1. -/
structure Peak where
  k : ℕ
  left : Side k
  right : Side (k+1)

def Peak.size (p : Peak) := p.k+1 + mass p.k p.left + mass (p.k+1) p.right

/-- The two sorted subsequences of an alternating-position composition.
The side coordinates are successive drops, with one subtracted from the
smallest part; a side of length k has size k plus its coordinate mass. -/
inductive Split where
  | even (k : ℕ) (odd even : Side k)
  | odd (k : ℕ) (odd : Side (k+1)) (even : Side k)

def Split.size : Split → ℕ
  | .even k a b => (k + mass k a) + (k + mass k b)
  | .odd k a b => (k+1 + mass (k+1) a) + (k + mass k b)

/-- Separate the raised-peak image, a repeated maximum on the right,
and the exceptional layouts having a next-to-maximum on the left. -/
def separate : Peak → Peak ⊕ Split
  | ⟨0, _, (0,_)⟩ => .inr (.even 0 PUnit.unit PUnit.unit)
  | ⟨0, _, (r+1,s)⟩ => .inr (.odd 0 (r,s) PUnit.unit)
  | ⟨k+1, l, (r+1,s)⟩ => .inr (.odd (k+1) (r,s) l)
  | ⟨k+1, (l+1,t), (0,s)⟩ => .inr (.even (k+1) s (l,t))
  | ⟨k+1, (0,t), (0,s)⟩ => .inl ⟨k,t,s⟩

def combine : Peak ⊕ Split → Peak
  | .inl ⟨k,l,r⟩ => ⟨k+1,(0,l),(0,r)⟩
  | .inr (.even 0 _ _) => ⟨0,PUnit.unit,(0,PUnit.unit)⟩
  | .inr (.even (k+1) a (b,t)) => ⟨k+1,(b+1,t),(0,a)⟩
  | .inr (.odd k (a,s) b) => ⟨k,b,(a+1,s)⟩

def peakEquiv : Peak ≃ Peak ⊕ Split where
  toFun := separate
  invFun := combine
  left_inv := by
    rintro ⟨k,l,r,s⟩
    cases k with
    | zero => cases l; cases s; cases r <;> rfl
    | succ k => rcases l with ⟨l,t⟩; cases l <;> cases r <;> rfl
  right_inv := by
    rintro (⟨k,l,r⟩ | e)
    · rfl
    · cases e with
      | even k a b =>
        cases k with
        | zero => cases a; cases b; rfl
        | succ k => rcases b with ⟨b,t⟩; rfl
      | odd k a b =>
        rcases a with ⟨a,s⟩
        cases k with
        | zero => cases b; rfl
        | succ k => rfl

theorem combine_size (x : Peak ⊕ Split) :
    (combine x).size = Sum.elim Peak.size Split.size x + 1 := by
  rcases x with p | b
  · rcases p with ⟨k,l,r⟩
    simp [combine, Peak.size, mass]
    omega
  · cases b with
    | odd k a b =>
      rcases a with ⟨a,s⟩
      simp [combine, Peak.size, Split.size, mass, Nat.mul_succ]
      omega
    | even k a b =>
      cases k with
      | zero => rfl
      | succ k =>
        rcases b with ⟨b,t⟩
        simp [combine, Peak.size, Split.size, mass, Nat.mul_succ]
        omega

abbrev Fiber {α : Type} (weight : α → ℕ) (n : ℕ) := { x : α // weight x = n }

def fiberEquiv (n : ℕ) : Fiber Peak.size (n+1) ≃ Fiber Peak.size n ⊕ Fiber Split.size n :=
  (peakEquiv.symm.subtypeEquiv (p := fun x => Sum.elim Peak.size Split.size x = n)
    (q := fun x => Peak.size x = n+1) (by
      intro x
      change Sum.elim Peak.size Split.size x = n ↔ (combine x).size = n+1
      rw [combine_size]
      omega)).symm.trans Equiv.subtypeSum

end UnimodalDifference

namespace UnimodalDifference

/-- Write the specified copies of the parts in descending order. -/
def expand : (k : ℕ) → Side k → List ℕ
  | 0, _ => []
  | k+1, (c,s) => List.replicate c (k+1) ++ expand k s

def multiplicities : (k : ℕ) → List ℕ → Side k
  | 0, _ => PUnit.unit
  | k+1, l => (l.count (k+1), multiplicities k l)

theorem expand_bound {k} (s : Side k) {a} (ha : a ∈ expand k s) :
    0 < a ∧ a ≤ k := by
  induction k with
  | zero => simp [expand] at ha
  | succ k ih =>
    rcases s with ⟨c,s⟩
    rcases List.mem_append.mp ha with h | h
    · have := List.eq_of_mem_replicate h
      omega
    · have := ih s h
      omega

theorem expand_sorted {k} (s : Side k) : (expand k s).Pairwise (· ≥ ·) := by
  induction k with
  | zero => simp [expand]
  | succ k ih =>
    rcases s with ⟨c,s⟩
    apply List.pairwise_append.mpr
    refine ⟨by simp, ih _, ?_⟩
    intro a ha b hb
    have hx := List.eq_of_mem_replicate ha
    have hy := expand_bound s hb
    omega

theorem expand_sum {k} (s : Side k) : (expand k s).sum = mass k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases s with ⟨c,s⟩
    simp [expand, mass, ih, Nat.mul_comm]

theorem count_expand_multiplicities (k a : ℕ) (l : List ℕ) :
    (expand k (multiplicities k l)).count a =
      if 0 < a ∧ a ≤ k then l.count a else 0 := by
  induction k with
  | zero => simp [expand]; omega
  | succ k ih =>
    by_cases h : k+1 = a
    · subst a
      simp [expand,multiplicities,ih]
    · simp only [multiplicities,expand,List.count_append,List.count_replicate,
          beq_iff_eq,ih, h, if_false,zero_add]
      split <;> split <;> omega

theorem expand_multiplicities {k} {l : List ℕ} (hs : l.Pairwise (· ≥ ·))
    (hb : ∀ a ∈ l, 0 < a ∧ a ≤ k) :
    expand k (multiplicities k l) = l := by
  refine List.Perm.eq_of_pairwise' (expand_sorted _) hs ?_
  apply List.perm_iff_count.mpr
  intro a
  rw [count_expand_multiplicities]
  split
  · rfl
  · exact (List.count_eq_zero.mpr (by intro h; exact ‹¬ _› (hb a h))).symm

theorem expand_injective (k : ℕ) : Function.Injective (expand k) := by
  induction k with
  | zero => intro x y h; cases x; cases y; rfl
  | succ k ih =>
    rintro ⟨c,s⟩ ⟨d,t⟩ h
    change List.replicate c _ ++ expand k s = List.replicate d _ ++ expand k t at h
    have hc := congrArg (List.count (k+1)) h
    have ns (u : Side k) : (expand k u).count (k+1) = 0 :=
      List.count_eq_zero.mpr (by intro h; have := expand_bound u h; omega)
    simp [ns] at hc
    subst d
    have e := List.append_cancel_left h
    exact Prod.ext rfl (ih e)

/-- A nonempty positive list cut at its first maximum. Parts weakly
increase before this maximum and weakly decrease after it. -/
def IsUnimodal (parts : List ℕ) : Prop :=
  ∃ (top : ℕ) (left right : List ℕ),
    parts = left ++ top :: right ∧ 0 < top ∧
    left.Pairwise (· ≤ ·) ∧ right.Pairwise (· ≥ ·) ∧
    (∀ x ∈ left, 0 < x ∧ x < top) ∧ (∀ x ∈ right, 0 < x ∧ x ≤ top)

def Peak.parts (p : Peak) : List ℕ :=
  (expand p.k p.left).reverse ++ (p.k+1) :: expand (p.k+1) p.right

theorem Peak.parts_sum (p : Peak) : p.parts.sum = p.size := by
  simp [Peak.parts,Peak.size,expand_sum]
  omega

theorem Peak.parts_unimodal (p : Peak) : IsUnimodal p.parts := by
  refine ⟨p.k+1, (expand p.k p.left).reverse, expand (p.k+1) p.right,
    rfl, by omega, ?_, expand_sorted _, ?_, fun _ h => expand_bound _ h⟩
  · simpa only [List.pairwise_reverse] using expand_sorted p.left
  · intro x hx
    have := expand_bound _ (List.mem_reverse.mp hx)
    omega

theorem Peak.parts_surj {l : List ℕ} (hl : IsUnimodal l) :
    ∃ p : Peak, p.parts = l := by
  obtain ⟨top,left,right,rfl,ht,hl,hr,hbl,hbr⟩ := hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : top ≠ 0)
  let a := multiplicities k left.reverse
  let b := multiplicities (k+1) right
  have ea : expand k a = left.reverse := by
    refine expand_multiplicities ?_ ?_
    · simpa only [List.pairwise_reverse] using hl
    · intro x hx
      have := hbl x (List.mem_reverse.mp hx)
      omega
  have eb : expand (k+1) b = right := expand_multiplicities hr hbr
  exact ⟨⟨k,a,b⟩, by simp [Peak.parts,ea,eb]⟩

theorem Peak.parts_max (p : Peak) :
    p.k+1 ∈ p.parts ∧ ∀ x ∈ p.parts, x ≤ p.k+1 := by
  constructor
  · simp [Peak.parts]
  · intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · have := expand_bound _ (List.mem_reverse.mp hm)
      omega
    · rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact (expand_bound _ hm).2

theorem first_peak_cut (k : ℕ) (left : Side k) (right : Side (k+1)) :
    (Peak.parts ⟨k,left,right⟩).takeWhile (fun x => decide (x ≤ k)) =
      (expand k left).reverse := by
  have bounded : ∀ x ∈ (expand k left).reverse, decide (x ≤ k) = true := by
    intro x hx
    exact decide_eq_true (expand_bound _ (List.mem_reverse.mp hx)).2
  simp only [Peak.parts, List.takeWhile_append_of_pos bounded]
  simp

theorem Peak.parts_injective : Function.Injective Peak.parts := by
  intro p q h
  have hp := q.parts_max.2 (p.k+1) (h ▸ p.parts_max.1)
  have hq := p.parts_max.2 (q.k+1) (h.symm ▸ q.parts_max.1)
  rcases p with ⟨k,l,r⟩
  rcases q with ⟨j,a,b⟩
  change k+1 ≤ j+1 at hp
  change j+1 ≤ k+1 at hq
  obtain rfl : k = j := by omega
  have hl := congrArg (fun xs : List ℕ => xs.takeWhile (fun x => decide (x ≤ k))) h
  simp only [first_peak_cut] at hl
  have hl' := congrArg List.reverse hl
  simp only [List.reverse_reverse] at hl'
  have e := expand_injective k hl'
  subst a
  change (expand k l).reverse ++ (_ :: expand (k+1) r) =
    (expand k l).reverse ++ (_ :: expand (k+1) b) at h
  have he := List.cons.inj (List.append_cancel_left h)
  have e := expand_injective (k+1) he.2
  subst b
  rfl

noncomputable def literalPeakEquiv (n : ℕ) :
    Fiber Peak.size n ≃ {l : List ℕ // IsUnimodal l ∧ l.sum = n} :=
  Equiv.ofBijective (fun p => ⟨p.val.parts, p.val.parts_unimodal, p.val.parts_sum.trans p.property⟩) (by
    constructor
    · intro p q h
      exact Subtype.ext (Peak.parts_injective (congrArg Subtype.val h))
    · rintro ⟨l,h,hs⟩
      obtain ⟨p,rfl⟩ := Peak.parts_surj h
      exact ⟨⟨p,p.parts_sum.symm.trans hs⟩, rfl⟩)

end UnimodalDifference

namespace UnimodalDifference

/-- Positive compositions in which a part dominates the part two places later. -/
def TwoStepLists (n : ℕ) :=
  { l : List ℕ // l.sum = n ∧ (∀ a ∈ l, 0 < a) ∧
    ∀ (i : ℕ) (h : i + 2 < l.length), l[i + 2] ≤ l[i] }

namespace TwoStep

/-- Reconstruct the two subsequences from their successive differences, reading
from their smallest parts upwards. -/
def evenList : (k : ℕ) → Side k → Side k → ℕ → ℕ → List ℕ
  | 0, _, _, _, _ => []
  | k+1, (x,xs), (y,ys), p, q =>
    (p+x) :: (q+y) :: evenList k xs ys (p+x) (q+y)

def oddList : (k : ℕ) → Side (k+1) → Side k → ℕ → ℕ → List ℕ
  | 0, (x,_), _, p, _ => [p+x]
  | k+1, (x,xs), (y,ys), p, q =>
    (p+x) :: (q+y) :: oddList k xs ys (p+x) (q+y)

def render (p q : ℕ) : Split → List ℕ
  | .even k a b => evenList k a b p q
  | .odd k a b => oddList k a b p q

def prependPair (x y : ℕ) : Split → Split
  | .even k a b => .even (k+1) (x,a) (y,b)
  | .odd k a b => .odd (k+1) (x,a) (y,b)

def encode (p q : ℕ) : List ℕ → Split
  | [] => .even 0 PUnit.unit PUnit.unit
  | [x] => .odd 0 (x-p,PUnit.unit) PUnit.unit
  | x::y::tail => prependPair (x-p) (y-q) (encode x y tail)

def valid (p q : ℕ) : List ℕ → Prop
  | [] => True
  | [x] => p ≤ x
  | x::y::tail => p ≤ x ∧ q ≤ y ∧ valid x y tail

theorem render_prepend (p q x y : ℕ) (s : Split) :
    render p q (prependPair x y s) = (p+x)::(q+y)::render (p+x) (q+y) s := by
  cases s <;> rfl

theorem render_encode (p q : ℕ) (l : List ℕ) (h : valid p q l) :
    render p q (encode p q l) = l := by
  match l with
  | [] => rfl
  | [x] =>
    change [p+(x-p)] = [x]
    change p ≤ x at h
    congr 1
    omega
  | x::y::t =>
    obtain ⟨hx,hy,ht⟩ := h
    have hx' : p + (x-p) = x := by omega
    have hy' : q + (y-q) = y := by omega
    rw [encode, render_prepend, hx', hy', render_encode x y t ht]

theorem valid_even (k : ℕ) (a b : Side k) (p q : ℕ) :
    valid p q (evenList k a b p q) := by
  induction k generalizing p q with
  | zero => trivial
  | succ k ih =>
    rcases a with ⟨x,a⟩
    rcases b with ⟨y,b⟩
    exact ⟨by omega, by omega, ih a b _ _⟩

theorem valid_odd (k : ℕ) (a : Side (k+1)) (b : Side k) (p q : ℕ) :
    valid p q (oddList k a b p q) := by
  induction k generalizing p q with
  | zero => rcases a with ⟨x,_⟩; change p ≤ p+x; omega
  | succ k ih =>
    rcases a with ⟨x,a⟩
    rcases b with ⟨y,b⟩
    exact ⟨by omega, by omega, ih a b _ _⟩

theorem encode_even (k : ℕ) (a b : Side k) (p q : ℕ) :
    encode p q (evenList k a b p q) = .even k a b := by
  induction k generalizing p q with
  | zero => cases a; cases b; rfl
  | succ k ih =>
    rcases a with ⟨x,a⟩
    rcases b with ⟨y,b⟩
    simp [evenList, encode, ih, prependPair]

theorem encode_odd (k : ℕ) (a : Side (k+1)) (b : Side k) (p q : ℕ) :
    encode p q (oddList k a b p q) = .odd k a b := by
  induction k generalizing p q with
  | zero => rcases a with ⟨x,r⟩; cases r; cases b; simp [oddList, encode]
  | succ k ih =>
    rcases a with ⟨x,a⟩
    rcases b with ⟨y,b⟩
    simp [oddList, encode, ih, prependPair]

theorem sum_even (k : ℕ) (a b : Side k) (p q : ℕ) :
    (evenList k a b p q).sum = k*p + mass k a + (k*q + mass k b) := by
  induction k generalizing p q with
  | zero => simp [evenList,mass]
  | succ k ih =>
    rcases a with ⟨x,a⟩
    rcases b with ⟨y,b⟩
    simp only [evenList,List.sum_cons,ih,mass]
    ring

theorem sum_odd (k : ℕ) (a : Side (k+1)) (b : Side k) (p q : ℕ) :
    (oddList k a b p q).sum = (k+1)*p + mass (k+1) a + (k*q + mass k b) := by
  induction k generalizing p q with
  | zero => rcases a with ⟨x,r⟩; simp [oddList,mass]
  | succ k ih =>
    rcases a with ⟨x,a⟩
    rcases b with ⟨y,b⟩
    simp only [oddList,List.sum_cons,ih,mass]
    ring

def asc (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i+2 < l.length), l[i] ≤ l[i+2]

def desc (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i+2 < l.length), l[i+2] ≤ l[i]

/-- The two initial lower bounds and the stride-two inequalities suffice. -/
theorem valid_iff (p q : ℕ) (l : List ℕ) :
    valid p q l ↔ (∀ (h : 0 < l.length), p ≤ l[0]) ∧
      (∀ (h : 1 < l.length), q ≤ l[1]) ∧ asc l := by
  match l with
  | [] => simp [valid, asc]
  | [x] => simp [valid, asc]
  | x::y::t =>
    rw [valid, valid_iff x y t]
    constructor
    · rintro ⟨hx,hy,hxt,hyt,ht⟩
      refine ⟨fun _ => hx, fun _ => hy, ?_⟩
      intro i hi
      match i with
      | 0 => exact hxt (by simpa using hi)
      | 1 => exact hyt (by simp only [List.length_cons] at hi; omega)
      | j+2 => exact ht j (by simp only [List.length_cons] at hi; omega)
    · rintro ⟨hx,hy,h⟩
      refine ⟨hx (by simp), hy (by simp), ?_, ?_, ?_⟩
      · intro h0
        exact h 0 (by simpa using h0)
      · intro h1
        exact h 1 (by simp only [List.length_cons]; omega)
      · intro i hi
        exact h (i+2) (by simp only [List.length_cons]; omega)

theorem positive_of_valid (p q : ℕ) (l : List ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : valid p q l) : ∀ a ∈ l, 0 < a := by
  match l with
  | [] => simp
  | [x] =>
    change p ≤ x at h
    simpa using (lt_of_lt_of_le hp h)
  | x::y::t =>
    obtain ⟨hx,hy,ht⟩ := h
    have xx := lt_of_lt_of_le hp hx
    have yy := lt_of_lt_of_le hq hy
    simpa using And.intro xx (And.intro yy (positive_of_valid x y t xx yy ht))

theorem valid_one (l : List ℕ) :
    valid 1 1 l ↔ (∀ a ∈ l, 0 < a) ∧ asc l := by
  constructor
  · intro h
    exact ⟨positive_of_valid 1 1 l (by decide) (by decide) h, ((valid_iff 1 1 l).mp h).2.2⟩
  · rintro ⟨hp,ha⟩
    exact (valid_iff 1 1 l).mpr ⟨fun _ => hp _ (List.getElem_mem _),
      fun _ => hp _ (List.getElem_mem _), ha⟩

theorem asc_reverse (l : List ℕ) : asc l.reverse ↔ desc l := by
  constructor
  · intro h i hi
    have hi' : l.length - (i+3) + 2 < l.reverse.length := by simpa using (show l.length - (i+3) + 2 < l.length by omega)
    have H := h (l.length - (i+3)) hi'
    simp only [List.getElem_reverse] at H
    convert H using 1 <;> congr 1 <;> omega
  · intro h i hi
    have hi' : i+2 < l.length := by simpa using hi
    have H := h (l.length - (i+3)) (by omega)
    simp only [List.getElem_reverse]
    convert H using 1 <;> congr 1 <;> omega

theorem encode_render (s : Split) : encode 1 1 (render 1 1 s) = s := by
  cases s with
  | even k a b => exact encode_even k a b 1 1
  | odd k a b => exact encode_odd k a b 1 1

theorem valid_render (s : Split) : valid 1 1 (render 1 1 s) := by
  cases s with
  | even k a b => exact valid_even k a b 1 1
  | odd k a b => exact valid_odd k a b 1 1

theorem sum_render (s : Split) : (render 1 1 s).sum = s.size := by
  cases s with
  | even k a b => simpa [render,Split.size] using sum_even k a b 1 1
  | odd k a b => simpa [render,Split.size] using sum_odd k a b 1 1

end TwoStep

/-- The split-coordinate model counts exactly the literal A342528 compositions. -/
def splitListEquiv (n : ℕ) : Fiber Split.size n ≃ TwoStepLists n where
  toFun s := by
    let l := TwoStep.render 1 1 s.val
    have hv := (TwoStep.valid_one l).mp (TwoStep.valid_render s.val)
    refine ⟨l.reverse, ?_, ?_, ?_⟩
    · simpa [l,TwoStep.sum_render] using s.property
    · simpa using hv.1
    · apply (TwoStep.asc_reverse _).mp
      simpa using hv.2
  invFun t := by
    let l := t.val.reverse
    have hv : TwoStep.valid 1 1 l :=
      (TwoStep.valid_one l).mpr ⟨by simpa [l] using t.property.2.1,
        (TwoStep.asc_reverse _).mpr t.property.2.2⟩
    refine ⟨TwoStep.encode 1 1 l, ?_⟩
    rw [← TwoStep.sum_render,TwoStep.render_encode _ _ _ hv]
    simpa [l] using t.property.1
  left_inv := by
    intro s
    apply Subtype.ext
    simp [TwoStep.encode_render]
  right_inv := by
    intro t
    apply Subtype.ext
    change (TwoStep.render 1 1 (TwoStep.encode 1 1 t.val.reverse)).reverse = _
    have h : TwoStep.valid 1 1 t.val.reverse :=
      (TwoStep.valid_one _).mpr ⟨by simpa using t.property.2.1,
        (TwoStep.asc_reverse _).mpr t.property.2.2⟩
    simp [TwoStep.render_encode _ _ _ h]

end UnimodalDifference

namespace UnimodalDifference

private def sides : (k n : ℕ) → List (Side k)
  | 0, _ => [PUnit.unit]
  | k+1, n => (List.range (n+1)).flatMap fun c => (sides k n).map (c, ·)

private theorem side_mem (k n : ℕ) (s : Side k) (h : mass k s ≤ n) :
    s ∈ sides k n := by
  induction k with
  | zero => cases s; exact List.Mem.head _
  | succ k ih =>
    rcases s with ⟨c,t⟩
    change (k+1)*c + mass k t ≤ n at h
    have hc : c < n+1 := by rw [Nat.succ_mul] at h; omega
    change (c,t) ∈ (List.range (n+1)).flatMap (fun a => (sides k n).map (a, ·))
    exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
      List.mem_map.mpr ⟨t,ih t (by omega),rfl⟩⟩

private def splitList (n : ℕ) : List Split :=
  (List.range (n+1)).flatMap fun k =>
    ((sides k n).flatMap fun a => (sides k n).map (Split.even k a)) ++
    ((sides (k+1) n).flatMap fun a => (sides k n).map (Split.odd k a))

private theorem split_mem (n : ℕ) (s : Split) (h : s.size = n) :
    s ∈ splitList n := by
  cases s with
  | even k a b =>
    change (k + mass k a) + (k + mass k b) = n at h
    simp only [splitList, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]
    exact ⟨k,by omega,Or.inl ⟨a,side_mem k n a (by omega),b,side_mem k n b (by omega),rfl⟩⟩
  | odd k a b =>
    change (k+1 + mass (k+1) a) + (k + mass k b) = n at h
    simp only [splitList, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]
    exact ⟨k,by omega,Or.inr ⟨a,side_mem (k+1) n a (by omega),b,side_mem k n b (by omega),rfl⟩⟩

instance (n : ℕ) : Finite (Fiber Split.size n) := by
  classical
  let S := (splitList n).toFinset
  apply Finite.of_injective (fun s : Fiber Split.size n => (⟨s.val, by
    simpa [S] using split_mem n s.val s.property⟩ : S))
  intro a b h
  exact Subtype.ext (congrArg (fun z : S => z.val) h)

instance (n : ℕ) : Finite (Fiber Peak.size n) := by
  induction n with
  | zero =>
    have : IsEmpty (Fiber Peak.size 0) := ⟨by
      rintro ⟨⟨k,l,r⟩,h⟩; simp [Peak.size] at h⟩
    infer_instance
  | succ n ih =>
    let _ : Finite (Fiber Peak.size n) := ih
    exact Finite.of_equiv _ (fiberEquiv n).symm

theorem count_fibers (n : ℕ) :
    Nat.card (Fiber Peak.size (n+1)) =
    Nat.card (Fiber Peak.size n) + Nat.card (Fiber Split.size n) := by
  rw [Nat.card_congr (fiberEquiv n), Nat.card_sum]

end UnimodalDifference

namespace UnimodalDifference

/-- Weakly unimodal compositions, including the empty composition of zero. -/
def UnimodalLists (n : ℕ) := {l : List ℕ // (l = [] ∨ IsUnimodal l) ∧ l.sum = n}

noncomputable def A001523 (n : ℕ) : ℕ := Nat.card (UnimodalLists n)

noncomputable def A342528 (n : ℕ) : ℕ := Nat.card (TwoStepLists n)

noncomputable def peakEquivOfPositive (n : ℕ) (hn : 0 < n) :
    Fiber Peak.size n ≃ UnimodalLists n :=
  (literalPeakEquiv n).trans (Equiv.subtypeEquivRight (by
    intro l
    constructor
    · rintro ⟨h,hs⟩
      exact ⟨Or.inr h,hs⟩
    · rintro ⟨h|h,hs⟩
      · subst l
        simp at hs
        omega
      · exact ⟨h,hs⟩))

/-- Chaz Reid's first-difference conjecture for the two OEIS sequences.
Both cardinalities count ordinary finite lists of positive integer parts. -/
theorem first_difference (n : ℕ) (hn : 2 ≤ n) :
    A001523 n - A001523 (n-1) = A342528 (n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  have h := count_fibers m
  rw [Nat.card_congr (peakEquivOfPositive (m+1) (by omega)),
      Nat.card_congr (peakEquivOfPositive m hm),
      Nat.card_congr (splitListEquiv m)] at h
  change A001523 (m+1) - A001523 m = A342528 m
  unfold A001523 A342528
  omega

#print axioms first_difference
end UnimodalDifference
