import Std
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort

/-! # The first difference between OEIS A401730 and A401732

The two increasing sequences agree through their first nine terms and differ
at the tenth. This file contains definitions, an exhaustive certified table,
proofs that the table covers every possible case below the cutoff, and the
result for mathematical primes and reduced rational numerators.
-/

/-! Definitions and explicit witnesses for the two OEIS sequences. -/
namespace KarttunenFirstDifference

abbrev Factor := Nat × Nat

def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p - 2)).all (fun j => p % (j + 2) != 0)

def primorialBelow (p : Nat) : Nat :=
  ((List.range p).filter isPrime).foldl (· * ·) 1

def inOrder : List Factor → Bool
  | [] => true
  | head :: rest => rest.all (fun x => decide (head.1 < x.1)) && inOrder rest

def value (fs : List Factor) : Nat :=
  fs.foldl (fun acc x => acc * x.1 ^ x.2) 1

def isAllowed (fs : List Factor) : Bool :=
  inOrder fs && fs.all (fun x => isPrime x.1 && decide (1 ≤ x.2 ∧ x.2 < x.1))

def numerator (fs : List Factor) : Nat :=
  let den := fs.foldl (fun acc x => acc * x.1) 1
  let num := fs.foldl (fun acc x => acc + x.2 * (den / x.1)) 0
  num / (Nat.gcd num den)

def weight (fs : List Factor) : Nat :=
  fs.foldl (fun acc x => acc + x.2 * primorialBelow x.1) 0

def A401730 (n : Nat) : Prop :=
  ∃ fs : List Factor, isAllowed fs = true ∧ value fs = n ∧ weight fs ∣ numerator fs

def A401732 (n : Nat) : Prop :=
  ∃ fs : List Factor, isAllowed fs = true ∧ value fs = n ∧ weight fs = numerator fs

def multiplePrefix : List Nat :=
  [1, 2, 10, 15, 225, 5005, 25050025, 4340324450, 125375375125,
   50726876775575, 627503752500625]

def equalityPrefix : List Nat :=
  [1, 2, 10, 15, 225, 5005, 25050025, 4340324450, 125375375125,
   627503752500625]

def PrefixClaim : Prop :=
  ∀ n : Nat, n ≤ 627503752500625 →
    ((A401730 n ↔ n ∈ multiplePrefix) ∧ (A401732 n ↔ n ∈ equalityPrefix))

structure Row where
  n : Nat
  factors : List Factor
  u : Nat
  v : Nat

def rows : List Row :=
  [⟨1, [], 0, 0⟩,
   ⟨2, [(2, 1)], 1, 1⟩,
   ⟨10, [(2, 1), (5, 1)], 7, 7⟩,
   ⟨15, [(3, 1), (5, 1)], 8, 8⟩,
   ⟨225, [(3, 2), (5, 2)], 16, 16⟩,
   ⟨5005, [(5, 1), (7, 1), (11, 1), (13, 1)], 2556, 2556⟩,
   ⟨25050025, [(5, 2), (7, 2), (11, 2), (13, 2)], 5112, 5112⟩,
   ⟨4340324450, [(2, 1), (5, 2), (7, 2), (11, 6)], 1333, 1333⟩,
   ⟨125375375125, [(5, 3), (7, 3), (11, 3), (13, 3)], 7668, 7668⟩,
   ⟨50726876775575, [(5, 2), (7, 4), (11, 3), (13, 3), (17, 2)], 135504, 67752⟩,
   ⟨627503752500625, [(5, 4), (7, 4), (11, 4), (13, 4)], 10224, 10224⟩]

def checkRow (r : Row) : Bool :=
  isAllowed r.factors && value r.factors == r.n &&
    numerator r.factors == r.u && weight r.factors == r.v

def isMultiple (r : Row) : Bool :=
  if r.v == 0 then r.u == 0 else r.u % r.v == 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem listed_factorizations :
    rows.all checkRow = true ∧
    (rows.filter isMultiple).map Row.n = multiplePrefix ∧
    (rows.filter (fun r => r.u == r.v)).map Row.n = equalityPrefix := by
  decide

theorem smaller_witness : A401730 50726876775575 :=
  ⟨[(5, 2), (7, 4), (11, 3), (13, 3), (17, 2)], by decide⟩

theorem larger_witness : A401732 627503752500625 :=
  ⟨[(5, 4), (7, 4), (11, 4), (13, 4)], by decide⟩

end KarttunenFirstDifference

namespace KarttunenFirstDifference.Table

abbrev Support := List (Nat × Nat)

def cutoff : Nat := 627503752500625

def primeData : Support :=
  ((List.range 44).filter isPrime).map fun p => (p, primorialBelow p)

def supports : Support → List Support
  | [] => [[]]
  | x :: xs =>
    let rest := supports xs
    rest ++ rest.map (x :: ·)

def rad (s : Support) : Nat := (s.map Prod.fst).prod

def leastWeight (s : Support) : Nat := (s.map Prod.snd).sum

/-- Divisibility of the reduced numerator implies divisibility of the raw
numerator. Only raw hits need a gcd calculation. -/
def pass (r k u v : Nat) : Bool :=
  if u % v = 0 then
    decide (k ∈ multiplePrefix ∧ (v = u / u.gcd r → k ∈ equalityPrefix))
  else true

def visit (r : Nat) : Support → Nat → Nat → Nat → Bool
  | [], k, u, v => pass r k u v
  | (p,w) :: rest, k, u, v =>
    ((List.range (p-1)).takeWhile (fun d => decide (k * p^d ≤ cutoff))).all
      (fun d => visit r rest (k * p^d) (u + (d+1)*(r/p)) (v + (d+1)*w))

def supportOk (s : Support) : Bool :=
  let r := rad s
  if s.isEmpty || decide (cutoff < r ∨ s.length * r ≤ leastWeight s) then true
  else visit r s r 0 0

/-- Split on whether the next prime belongs to the support. This tree can
be evaluated without constructing a list containing all 16,384 supports. -/
def forest (pre : Support) : Support → Bool
  | [] => supportOk pre
  | x :: xs => forest pre xs && forest (pre ++ [x]) xs

theorem forest_sound (pre xs s : Support) (h : forest pre xs = true)
    (hs : s ∈ supports xs) : supportOk (pre ++ s) = true := by
  induction xs generalizing pre s with
  | nil =>
    simp [supports] at hs
    subst s
    simpa [forest] using h
  | cons x xs ih =>
    simp only [forest, Bool.and_eq_true] at h
    simp only [supports, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨s, hs, rfl⟩
    · exact ih pre _ h.1 hs
    · simpa [List.append_assoc] using ih (pre ++ [x]) _ h.2 hs

end KarttunenFirstDifference.Table

namespace KarttunenFirstDifference

def primesOf (fs : List Factor) := fs.map Prod.fst
def radical (fs : List Factor) := (primesOf fs).prod
def val (fs : List Factor) := (fs.map (fun x => x.1 ^ x.2)).prod
def raw (r : Nat) (fs : List Factor) := (fs.map (fun x => x.2 * (r / x.1))).sum
def wgt (fs : List Factor) := (fs.map (fun x => x.2 * primorialBelow x.1)).sum

theorem foldProd {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc * f x) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs h => simp [h,Nat.mul_assoc]

theorem foldSum {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs h => simp [h,Nat.add_assoc]

theorem value_eq (fs : List Factor) : value fs = val fs := by
  simp [value, val,foldProd]
theorem numerator_eq (fs : List Factor) :
    numerator fs = raw (radical fs) fs / Nat.gcd (raw (radical fs) fs) (radical fs) := by
  simp [numerator,raw,radical,primesOf,foldProd,foldSum]
theorem weight_eq (fs : List Factor) : weight fs = wgt fs := by
  simp [weight,wgt,foldSum]

theorem allowed_parts {fs : List Factor} (h : isAllowed fs = true) :
    inOrder fs = true ∧ ∀ x ∈ fs, isPrime x.1 = true ∧ 1 ≤ x.2 ∧ x.2 < x.1 := by
  simpa [isAllowed] using h

theorem prime_ge_two {p : Nat} (hp : isPrime p = true) : 2 ≤ p := by
  exact (Bool.and_eq_true_iff.mp hp).1 |> of_decide_eq_true

theorem ordered_primes {fs : List Factor} (h : inOrder fs = true) :
    (primesOf fs).Pairwise (· < ·) := by
  induction fs with
  | nil => simp [primesOf]
  | cons x xs ih =>
    simp only [inOrder,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at h
    simpa [primesOf] using And.intro h.1 (ih h.2)

theorem radical_pos {fs : List Factor} (h : ∀ x ∈ fs, 0 < x.1) : 0 < radical fs := by
  induction fs with
  | nil => simp [radical,primesOf]
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem radical_le_val {fs : List Factor} (h : ∀ x ∈ fs, 0 < x.1 ∧ 1 ≤ x.2) :
    radical fs ≤ val fs := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    apply Nat.mul_le_mul _ (ih (fun y hy => h y (by simp [hy])))
    calc x.1 = x.1^1 := by simp
         _ ≤ x.1^x.2 := Nat.pow_le_pow_right hx.1 hx.2

def lowerProd (a : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => a * lowerProd (a+1) k

theorem lowerProd_le {fs : List Factor} (a : Nat)
    (ho : inOrder fs = true) (hd : ∀ x ∈ fs, a ≤ x.1) :
    lowerProd a fs.length ≤ radical fs := by
  induction fs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [inOrder,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ho
    have hx := hd x (by simp)
    apply Nat.mul_le_mul hx
    exact ih (a+1) ho.2 (fun y hy => by have := ho.1 y hy; omega)

theorem lowerProd_mono (a : Nat) (ha : 0 < a) {m n : Nat} (h : m ≤ n) :
    lowerProd a m ≤ lowerProd a n := by
  induction m generalizing a n with
  | zero =>
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      change 1 ≤ a * lowerProd (a+1) n
      apply Nat.mul_pos ha
      exact ih (a+1) (by omega) (by omega)
  | succ m ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Nat.mul_le_mul_left a (ih (a+1) (by omega) (by omega))

theorem total_exponent_bounds {fs : List Factor} (h : isAllowed fs = true)
    (hv : value fs ≤ 627503752500625) :
    fs.length ≤ 20 ∧ radical fs ≤ 627503752500625 := by
  obtain ⟨ho,hp⟩ := allowed_parts h
  have hpos := fun x hx => prime_ge_two (hp x hx).1
  have hr := radical_le_val (fs:=fs) (fun x hx => ⟨by have := hpos x hx; omega, (hp x hx).2.1⟩)
  rw [value_eq] at hv
  refine ⟨?_,hr.trans hv⟩
  by_contra! hh
  have hc := lowerProd_le 2 ho hpos
  have hd := lowerProd_mono 2 (by decide) (show 20 ≤ fs.length by omega)
  have he : 627503752500625 < lowerProd 2 20 := by decide
  omega

theorem raw_upper {r : Nat} {fs : List Factor}
    (h : ∀ x ∈ fs, x.2 < x.1) : raw r fs ≤ fs.length * r := by
  induction fs with
  | nil => simp [raw]
  | cons x xs ih =>
    have he := h x (by simp)
    have hh := Nat.mul_le_mul_right (r / x.1) (Nat.le_of_lt he)
    have hc := Nat.div_mul_le_self r x.1
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [raw,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    rw [Nat.mul_comm x.1] at hh
    omega

theorem positive_raw {fs : List Factor} (hn : fs ≠ []) (h : isAllowed fs = true) :
    0 < raw (radical fs) fs := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨_,hp⟩ := allowed_parts h
  have hx := hp x (by simp)
  have hpp := prime_ge_two hx.1
  have htail := radical_pos (fs:=xs) (fun y hy => by have := prime_ge_two (hp y (by simp [hy])).1; omega)
  have hlarge : x.1 ≤ radical (x::xs) := by
    change x.1 ≤ x.1 * radical xs
    simpa using Nat.mul_le_mul_left x.1 htail
  have hdiv := Nat.div_pos hlarge (by omega : 0 < x.1)
  change 0 < x.2 * (radical (x :: xs) / x.1) + raw (radical (x::xs)) xs
  have := Nat.mul_pos hx.2.1 hdiv
  omega

theorem numerator_pos {fs : List Factor} (hn : fs ≠ []) (h : isAllowed fs = true) :
    0 < numerator fs := by
  rw [numerator_eq]
  have hh := positive_raw hn h
  exact Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hh)

theorem primorial_mono {p q : Nat} (h : p ≤ q) : primorialBelow p ≤ primorialBelow q := by
  induction h with
  | refl => rfl
  | step h ih =>
    rename_i m
    simp only [primorialBelow,List.range_succ,List.filter_append,List.foldl_append] at *
    by_cases hm : isPrime m = true
    · simp only [List.filter_cons_of_pos hm,List.filter_nil,List.foldl_cons,List.foldl_nil]
      have hm2 := prime_ge_two hm
      exact ih.trans (by simpa using Nat.mul_le_mul_left _ (show 1 ≤ m by omega))
    · simpa [hm] using ih

theorem weight_dominates {fs : List Factor} {x : Factor} (hx : x ∈ fs)
    (he : 1 ≤ x.2) : primorialBelow x.1 ≤ weight fs := by
  rw [weight_eq]
  have hw : x.2 * primorialBelow x.1 ∈ fs.map (fun y => y.2 * primorialBelow y.1) :=
    List.mem_map_of_mem hx
  have nat_mem_le_sum (l : List Nat) {n : Nat} (h : n ∈ l) : n ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := ih h; omega
  have hh := nat_mem_le_sum _ hw
  have hc := Nat.mul_le_mul_right (primorialBelow x.1) he
  simpa [wgt] using le_trans (by simpa using hc) (by simpa using hh)

theorem cutoff {fs : List Factor} (ha : isAllowed fs = true)
    (hk : value fs ≤ 627503752500625) (hm : weight fs ∣ numerator fs) :
    ∀ x ∈ fs, x.1 < 44 := by
  intro x hx
  have hn : fs ≠ [] := by intro h; simp [h] at hx
  have hb := total_exponent_bounds ha hk
  obtain ⟨_,hp⟩ := allowed_parts ha
  have hu := raw_upper (r:=radical fs) (fun y hy => (hp y hy).2.2)
  have hnpos := numerator_pos hn ha
  have hw := weight_dominates hx (hp x hx).2.1
  have hw' := Nat.le_of_dvd hnpos hm
  have huv : numerator fs ≤ raw (radical fs) fs := by
    rw [numerator_eq]; exact Nat.div_le_self _ _
  have hmax := Nat.mul_le_mul hb.1 hb.2
  by_contra! hh
  have ht := primorial_mono hh
  have hc : 20 * 627503752500625 < primorialBelow 44 := by decide
  omega

end KarttunenFirstDifference

namespace KarttunenFirstDifference

def weightedPrimes (fs : List Factor) : Table.Support :=
  (primesOf fs).map (fun p => (p, primorialBelow p))

theorem mem_supports_of_sublist {s xs : Table.Support} (h : s.Sublist xs) :
    s ∈ Table.supports xs := by
  induction h with
  | slnil => simp [Table.supports]
  | cons x h ih => exact List.mem_append_left _ ih
  | cons_cons x h ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem mem_prime_supports {fs : List Factor} (ha : isAllowed fs = true)
    (hk : value fs ≤ 627503752500625) (hm : weight fs ∣ numerator fs) :
    weightedPrimes fs ∈ Table.supports Table.primeData := by
  obtain ⟨ho,hp⟩ := allowed_parts ha
  have hh := cutoff ha hk hm
  have hordered := ordered_primes ho
  have hsub : primesOf fs ⊆ (List.range 44).filter isPrime := by
    intro p h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hh x hx),(hp x hx).1⟩
  have hs : ((List.range 44).filter isPrime).Pairwise (· < ·) := by decide
  have hs' := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hordered.nodup hsub) hordered hs
  exact mem_supports_of_sublist (hs'.map _)

theorem rad_weighted (fs : List Factor) : Table.rad (weightedPrimes fs) = radical fs := by
  simp [Table.rad,weightedPrimes,radical,Function.comp_def]

theorem low_weight_bound {fs : List Factor} (h : ∀ x ∈ fs, 1 ≤ x.2) :
    Table.leastWeight (weightedPrimes fs) ≤ weight fs := by
  rw [weight_eq]
  induction fs with
  | nil => simp [Table.leastWeight,weightedPrimes,primesOf,wgt]
  | cons x xs ih =>
    change primorialBelow x.1 + Table.leastWeight (weightedPrimes xs) ≤ x.2 * primorialBelow x.1 + wgt xs
    apply Nat.add_le_add _ (ih (fun y hy => h y (by simp [hy])))
    simpa using Nat.mul_le_mul_right (primorialBelow x.1) (h x (by simp))

theorem raw_strict {fs : List Factor} (hn : fs ≠ []) (ha : isAllowed fs = true) :
    raw (radical fs) fs < fs.length * radical fs := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨_,hp⟩ := allowed_parts ha
  have hx := hp x (by simp)
  let r := radical (x::xs)
  have hxp := prime_ge_two hx.1
  have htail := radical_pos (fs:=xs) (fun y hy => by have := prime_ge_two (hp y (by simp [hy])).1; omega)
  have hlarge : x.1 ≤ r := by
    change x.1 ≤ x.1 * radical xs
    simpa using Nat.mul_le_mul_left x.1 htail
  have hdiv := Nat.div_pos hlarge (by omega : 0 < x.1)
  have hd := Nat.mul_lt_mul_of_pos_right hx.2.2 hdiv
  have hu := Nat.div_mul_le_self r x.1
  rw [Nat.mul_comm x.1] at hd
  have ht := raw_upper (r:=r) (fun y (hy : y ∈ xs) => (hp y (by simp [hy])).2.2)
  change x.2 * (r / x.1) + raw r xs < (xs.length+1)*r
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem support_guard {fs : List Factor} (hn : fs ≠ []) (ha : isAllowed fs = true)
    (hk : value fs ≤ 627503752500625) (hm : weight fs ∣ numerator fs) :
    (weightedPrimes fs).isEmpty = false ∧
    Table.rad (weightedPrimes fs) ≤ Table.cutoff ∧
    Table.leastWeight (weightedPrimes fs) < (weightedPrimes fs).length * Table.rad (weightedPrimes fs) := by
  have hr := (total_exponent_bounds ha hk).2
  have hpos := numerator_pos hn ha
  have hweight := Nat.le_of_dvd hpos hm
  have hlow := low_weight_bound (fs:=fs) (fun x hx => ((allowed_parts ha).2 x hx).2.1)
  have hu : numerator fs ≤ raw (radical fs) fs := by rw [numerator_eq]; exact Nat.div_le_self _ _
  have hs := raw_strict hn ha
  rw [rad_weighted]
  refine ⟨?_,hr,?_⟩
  · cases fs with
    | nil => contradiction
    | cons => rfl
  · simpa [weightedPrimes,primesOf] using hlow.trans_lt (hweight.trans_lt (hu.trans_lt hs))

theorem val_as_extra {fs : List Factor} (ha : isAllowed fs = true) :
    radical fs * (fs.map (fun x => x.1 ^ (x.2-1))).prod = value fs := by
  rw [value_eq]
  have hp := (allowed_parts ha).2
  clear ha
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    have hx := (hp x (by simp)).2.1
    have htail := ih (fun y hy => hp y (by simp [hy]))
    change (x.1 * radical xs) * (x.1 ^ (x.2-1) * _) = x.1 ^ x.2 * val xs
    rw [← htail, mul_mul_mul_comm, ← Nat.pow_succ']
    congr 2
    omega

end KarttunenFirstDifference

namespace KarttunenFirstDifference

theorem by_rows {r : Row} (h : r ∈ rows) :
    isAllowed r.factors = true ∧ value r.factors = r.n ∧
      numerator r.factors = r.u ∧ weight r.factors = r.v := by
  have ht := List.all_eq_true.mp listed_factorizations.1 r h
  simpa [checkRow, and_assoc] using ht

theorem multiple_of_mem_prefix {n : Nat} (hn : n ∈ multiplePrefix) : A401730 n := by
  rw [← listed_factorizations.2.1] at hn
  obtain ⟨r,hrs,rfl⟩ := List.mem_map.mp hn
  obtain ⟨hm,h⟩ := List.mem_filter.mp hrs
  obtain ⟨ha,hv,hu,hw⟩ := by_rows hm
  refine ⟨r.factors,ha,hv,?_⟩
  rw [hu,hw]
  by_cases hz : r.v = 0
  · have hr : r.u = 0 := by simpa [isMultiple,hz] using h
    simp [hz,hr]
  · have hr : r.u % r.v = 0 := by simpa [isMultiple,hz] using h
    exact Nat.dvd_of_mod_eq_zero hr

theorem equal_of_mem_prefix {n : Nat} (hn : n ∈ equalityPrefix) : A401732 n := by
  rw [← listed_factorizations.2.2] at hn
  obtain ⟨r,hrs,rfl⟩ := List.mem_map.mp hn
  obtain ⟨hm,h⟩ := List.mem_filter.mp hrs
  obtain ⟨ha,hv,hu,hw⟩ := by_rows hm
  exact ⟨r.factors,ha,hv,hw.trans ((of_decide_eq_true (by simpa using h : decide (r.u = r.v) = true)).symm.trans hu.symm)⟩

end KarttunenFirstDifference

namespace KarttunenFirstDifference

private theorem rank_of_bounded_list (P : Nat → Prop) (xs : List Nat) (M n i : Nat)
    (h : ∀ k ≤ M, P k ↔ k ∈ xs) (hn : n ≤ M) (hm : n ∈ xs)
    (hi : (xs.toFinset.filter (· < n)).card = i) : Nat.nth P i = n := by
  classical
  have he : ((Finset.range n).filter P) = xs.toFinset.filter (· < n) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
    constructor
    · rintro ⟨hlt,hp⟩
      exact ⟨(h m (by omega)).mp hp,hlt⟩
    · rintro ⟨hm,hlt⟩
      exact ⟨hlt,(h m (by omega)).mpr hm⟩
  have hc : Nat.count P n = i := by rw [Nat.count_eq_card_filter_range, he, hi]
  rw [← hc]
  exact Nat.nth_count ((h n hn).mpr hm)

theorem ordered_terms_of_prefix (h : PrefixClaim) :
    (∀ i < 9, Nat.nth A401730 i = Nat.nth A401732 i) ∧
    Nat.nth A401730 9 = 50726876775575 ∧
    Nat.nth A401732 9 = 627503752500625 := by
  have ha (i : Fin 10) :
      let n := multiplePrefix[i.val]!
      n ≤ 627503752500625 ∧ n ∈ multiplePrefix ∧
        (multiplePrefix.toFinset.filter (· < n)).card = i.val := by
    revert i; decide
  have hb (i : Fin 10) :
      let n := equalityPrefix[i.val]!
      n ≤ 627503752500625 ∧ n ∈ equalityPrefix ∧
        (equalityPrefix.toFinset.filter (· < n)).card = i.val := by
    revert i; decide
  have hm (i : Fin 10) : Nat.nth A401730 i.val = multiplePrefix[i.val]! :=
    rank_of_bounded_list _ _ _ _ _ (fun k hk => (h k hk).1) (ha i).1 (ha i).2.1 (ha i).2.2
  have he (i : Fin 10) : Nat.nth A401732 i.val = equalityPrefix[i.val]! :=
    rank_of_bounded_list _ _ _ _ _ (fun k hk => (h k hk).2) (hb i).1 (hb i).2.1 (hb i).2.2
  refine ⟨?_,hm 9,he 9⟩
  intro i hi
  let j : Fin 10 := ⟨i,by omega⟩
  have eq9 : ∀ q : Fin 9, multiplePrefix[q.val]! = equalityPrefix[q.val]! := by decide
  exact (hm j).trans ((eq9 ⟨i,hi⟩).trans (he j).symm)

end KarttunenFirstDifference

namespace KarttunenFirstDifference.Table

def extra (fs : List Factor) : Nat := (fs.map fun x => x.1 ^ (x.2 - 1)).prod

private theorem extra_pos {fs : List Factor} (ha : ∀ x ∈ fs, 0 < x.1) :
    0 < extra fs := by
  induction fs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (Nat.pow_pos (ha x (by simp))) (ih fun y hy => ha y (by simp [hy]))

private theorem take_sorted {f : Nat → Bool} {a : Nat} {xs : List Nat}
    (hs : xs.Pairwise (· ≤ ·)) (ha : a ∈ xs)
    (hf : ∀ b, b ≤ a → f b = true) : a ∈ xs.takeWhile f := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hh := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with h | h
    · subst a
      rw [List.takeWhile_cons_of_pos (hf b (Nat.le_refl _))]
      exact .head _
    · rw [List.takeWhile_cons_of_pos (hf b (hh.1 _ h))]
      exact .tail _ (ih hh.2 h)

private theorem pass_sound {r k u v : Nat} (hp : pass r k u v = true) :
    (v ∣ u / u.gcd r → k ∈ multiplePrefix) ∧
    (v = u / u.gcd r → k ∈ equalityPrefix) := by
  have hd : u / u.gcd r ∣ u := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u r)
  constructor
  · intro hv
    have hm := Nat.mod_eq_zero_of_dvd (dvd_trans hv hd)
    simp [pass, hm] at hp
    exact hp.1
  · intro hv
    have hm := Nat.mod_eq_zero_of_dvd (hv ▸ hd : v ∣ u)
    simp only [pass, if_pos hm, decide_eq_true_eq] at hp
    exact hp.2 hv

theorem visit_sound (fs : List Factor) (r k u v : Nat)
    (ha : ∀ x ∈ fs, 1 ≤ x.2 ∧ x.2 < x.1)
    (hk : k * extra fs ≤ cutoff)
    (hc : visit r (weightedPrimes fs) k u v = true) :
    (v + wgt fs ∣ (u + raw r fs) / (u + raw r fs).gcd r →
       k * extra fs ∈ multiplePrefix) ∧
    (v + wgt fs = (u + raw r fs) / (u + raw r fs).gcd r →
       k * extra fs ∈ equalityPrefix) := by
  induction fs generalizing k u v with
  | nil => simpa [wgt, raw, extra] using (pass_sound hc)
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    have he := ha (p,e) (by simp)
    change 1 ≤ e ∧ e < p at he
    have ht : ∀ y ∈ xs, 1 ≤ y.2 ∧ y.2 < y.1 :=
      fun y hy => ha y (by simp [hy])
    have hpos : 0 < extra xs := extra_pos (fun y hy => by have := ht y hy; omega)
    change k * (p^(e-1) * extra xs) ≤ cutoff at hk
    rw [← Nat.mul_assoc] at hk
    have hstep := (Nat.le_mul_of_pos_right (k * p^(e-1)) hpos).trans hk
    have hm : e-1 ∈ (List.range (p-1)).takeWhile (fun d => decide (k*p^d ≤ cutoff)) := by
      apply take_sorted List.pairwise_le_range (List.mem_range.mpr (by omega))
      intro b hb
      exact decide_eq_true ((Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) hb)).trans hstep)
    have hnext := List.all_eq_true.mp hc (e-1) hm
    have hsucc : e-1+1 = e := by omega
    change visit r (weightedPrimes xs) (k*p^(e-1))
      (u + (e-1+1)*(r/p)) (v + (e-1+1)*primorialBelow p) = true at hnext
    rw [hsucc] at hnext
    simpa [extra, wgt, raw, Nat.add_assoc, Nat.mul_assoc] using
      (ih (k*p^(e-1)) (u+e*(r/p)) (v+e*primorialBelow p) ht hk hnext)

end KarttunenFirstDifference.Table

namespace KarttunenFirstDifference

/-- Trial division in the certificate recognizes Mathlib's primes. -/
theorem isPrime_iff (p : ℕ) : isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne]
  constructor
  · rintro ⟨hp,ht⟩
    refine ⟨hp,fun m hm hmp hd => ?_⟩
    have hn := ht (m-2) (by omega)
    have he : m-2+2 = m := by omega
    exact hn (by rw [he]; exact Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hp,ht⟩
    refine ⟨hp,fun j hj hm => ?_⟩
    exact ht (j+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hm)

theorem member_dvd_radical {fs : List Factor} {x : Factor} (hx : x ∈ fs) :
    x.1 ∣ radical fs := by
  induction fs with
  | nil => cases hx
  | cons y ys ih =>
    change x.1 ∣ y.1 * radical ys
    rcases List.mem_cons.mp hx with rfl | hh
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hh) _

/-- Sum of the ordinary rational contributions of the listed prime powers. -/
def exponentQuotient (fs : List Factor) : ℚ :=
  (fs.map (fun x => (x.2 : ℚ) / (x.1 : ℚ))).sum

theorem raw_eq_quotient_mul (r : ℕ) (fs : List Factor)
    (hd : ∀ x ∈ fs, x.1 ∣ r) (hp : ∀ x ∈ fs, 0 < x.1) :
    (raw r fs : ℚ) = exponentQuotient fs * (r : ℚ) := by
  induction fs with
  | nil => simp [raw,exponentQuotient]
  | cons x xs ih =>
    have ht := ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))
      (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hx : (x.1 : ℚ) ≠ 0 := by exact_mod_cast (hp x List.mem_cons_self).ne'
    change ((x.2 * (r / x.1) + raw r xs : ℕ) : ℚ) =
      ((x.2 : ℚ) / x.1 + exponentQuotient xs) * r
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_div (K := ℚ) (hd x List.mem_cons_self) hx, ht, add_mul]
    simp only [div_eq_mul_inv]
    ring

/-- The certificate's integer numerator equals the numerator of the reduced
rational sum, including the empty factorization of 1. -/
theorem numerator_rational {fs : List Factor} (h : isAllowed fs = true) :
    (numerator fs : ℤ) = (exponentQuotient fs).num := by
  have hp (x : Factor) (hx : x ∈ fs) : 0 < x.1 := by
    have hh := prime_ge_two ((allowed_parts h).2 x hx).1
    omega
  have hr := radical_pos hp
  have hrq : (radical fs : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnum := raw_eq_quotient_mul (radical fs) fs (fun _ hx => member_dvd_radical hx) hp
  have heq : mkRat (raw (radical fs) fs : ℤ) (radical fs) = exponentQuotient fs := by
    rw [Rat.mkRat_eq_div]
    simp only [Int.cast_natCast]
    exact (div_eq_iff hrq).mpr hnum
  rw [← heq, Rat.num_mkRat, if_neg hr.ne', numerator_eq, Nat.gcd_comm]
  rfl

/-- The certificate's lower primorial is the ordinary product of all
mathematical primes strictly below p. -/
theorem primorialBelow_prime (p : ℕ) :
    primorialBelow p = ((List.range p).filter (fun q => decide q.Prime)).prod := by
  have hp : isPrime = fun q => decide q.Prime := by
    funext q
    by_cases h : q.Prime
    · simp [h,(isPrime_iff q).mpr h]
    · cases hq : isPrime q with
      | false => simp [h]
      | true => exact False.elim (h ((isPrime_iff q).mp hq))
  rw [primorialBelow,hp]
  simpa using foldProd (fun n : ℕ => n) ((List.range p).filter (fun q => decide q.Prime)) 1

theorem primorialBelow_succ_eq (p : ℕ) : primorialBelow (p+1) = primorial p := by
  rw [primorialBelow_prime, primorial]
  let l := (List.range (p+1)).filter (fun q => decide q.Prime)
  have hn : l.Nodup := List.Nodup.filter _ List.nodup_range
  have he : l.toFinset = (Finset.range (p+1)).filter Nat.Prime := by
    ext q
    simp [l]
  exact (show l.prod = l.toFinset.prod id by simpa using (List.prod_toFinset id hn).symm).trans
    (by rw [he]; rfl)

/-- At a prime, the product of strictly smaller primes is its primorial
divided by the prime, the definition used in A276085. -/
theorem primorialBelow_at_prime {p : ℕ} (hp : p.Prime) :
    primorialBelow p = primorial p / p := by
  have hs := primorialBelow_succ_eq p
  have htest : isPrime p = true := (isPrime_iff _).mpr hp
  change (((List.range (p+1)).filter isPrime).foldl (· * ·) 1) = _ at hs
  simp only [List.range_succ,List.filter_append,List.filter_cons_of_pos htest,
    List.filter_nil,List.foldl_append,List.foldl_cons,List.foldl_nil] at hs
  rw [← hs, Nat.mul_div_cancel _ hp.pos]
  rfl

/-- An ordinary strictly ordered prime-power factorization of n in which each
exponent is positive and smaller than its prime. -/
def PrimePowers (n : ℕ) (fs : List Factor) : Prop :=
  (fs.map Prod.fst).Pairwise (· < ·) ∧
  (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2 ∧ x.2 < x.1) ∧
  (fs.map (fun x => x.1 ^ x.2)).prod = n

theorem inOrder_iff_pairwise (fs : List Factor) :
    inOrder fs = true ↔ (fs.map Prod.fst).Pairwise (· < ·) := by
  induction fs with
  | nil => simp [inOrder]
  | cons x xs ih => simp [inOrder,ih]

theorem primePowers_iff {n : ℕ} {fs : List Factor} :
    PrimePowers n fs ↔ isAllowed fs = true ∧ value fs = n := by
  simp [PrimePowers,isAllowed,inOrder_iff_pairwise,isPrime_iff,value_eq,val,and_assoc]

def primorialWeight (fs : List Factor) :=
  (fs.map (fun x => x.2 * (primorial x.1 / x.1))).sum

theorem weight_primorialWeight {fs : List Factor} (h : isAllowed fs = true) :
    weight fs = primorialWeight fs := by
  rw [weight_eq]
  unfold wgt primorialWeight
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [primorialBelow_at_prime ((isPrime_iff _).mp ((allowed_parts h).2 x hx).1)]

/-- Literal, standard-arithmetic interpretation of OEIS A401730. -/
theorem A401730_mathlib (n : ℕ) :
    A401730 n ↔ ∃ fs, PrimePowers n fs ∧
      (primorialWeight fs : ℤ) ∣ (exponentQuotient fs).num := by
  constructor
  · rintro ⟨fs,ha,hv,hd⟩
    refine ⟨fs,primePowers_iff.mpr ⟨ha,hv⟩,?_⟩
    rw [← numerator_rational ha, ← weight_primorialWeight ha]
    exact_mod_cast hd
  · rintro ⟨fs,h,hd⟩
    obtain ⟨ha,hv⟩ := primePowers_iff.mp h
    refine ⟨fs,ha,hv,?_⟩
    rw [← numerator_rational ha, ← weight_primorialWeight ha] at hd
    exact_mod_cast hd

/-- Literal, standard-arithmetic interpretation of OEIS A401732. -/
theorem A401732_mathlib (n : ℕ) :
    A401732 n ↔ ∃ fs, PrimePowers n fs ∧
      (primorialWeight fs : ℤ) = (exponentQuotient fs).num := by
  constructor
  · rintro ⟨fs,ha,hv,he⟩
    refine ⟨fs,primePowers_iff.mpr ⟨ha,hv⟩,?_⟩
    rw [← numerator_rational ha, ← weight_primorialWeight ha, he]
  · rintro ⟨fs,h,he⟩
    obtain ⟨ha,hv⟩ := primePowers_iff.mp h
    refine ⟨fs,ha,hv,?_⟩
    rw [← numerator_rational ha, ← weight_primorialWeight ha] at he
    exact_mod_cast he

end KarttunenFirstDifference

namespace KarttunenFirstDifference

private def exponent (p : ℕ) : List Factor → ℕ
  | [] => 0
  | (q,e)::fs => (if q = p then e else 0) + exponent p fs

private theorem val_positive {fs : List Factor} (h : ∀ x ∈ fs, x.1.Prime) :
    0 < val fs := by
  induction fs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem factorization_val {fs : List Factor} (h : ∀ x ∈ fs, x.1.Prime) (p : ℕ) :
    (val fs).factorization p = exponent p fs := by
  induction fs with
  | nil => simp [val,exponent]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    have hp := h (q,e) (by simp)
    have ht := fun y (hy : y ∈ xs) => h y (List.mem_cons_of_mem _ hy)
    change (q ^ e * val xs).factorization p = (if q=p then e else 0) + _
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (val_positive ht).ne',
      hp.factorization_pow, Finsupp.add_apply, ih ht]
    by_cases he : q=p <;> simp [he]

private theorem exponent_zero {p : ℕ} {fs : List Factor}
    (h : ∀ x ∈ fs, x.1 ≠ p) : exponent p fs = 0 := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    have hx := h (q,e) (by simp)
    simpa [exponent, (show q ≠ p from hx)] using ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem exponent_lt {fs : List Factor} (h : isAllowed fs = true) {p : ℕ}
    (hp : p.Prime) : exponent p fs < p := by
  induction fs with
  | nil => exact hp.pos
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨ho,hh⟩ := allowed_parts h
    have hh' (y) (hy : y ∈ xs) := hh y (List.mem_cons_of_mem _ hy)
    have hx := hh (q,e) (by simp)
    simp only [inOrder,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ho
    have ht : isAllowed xs = true := by simpa [isAllowed] using And.intro ho.2 hh'
    by_cases he : q=p
    · subst q
      have hz := exponent_zero (p:=p) (fs:=xs) (fun y hy => by
        have hb : p < y.1 := ho.1 y hy
        omega)
      simpa [exponent,hz] using hx.2.2
    · simpa [exponent,he] using ih ht

def canonicalFactors (n : ℕ) : List Factor :=
  n.primeFactors.sort.map (fun p => (p,n.factorization p))

theorem canonicalFactors_value {n : ℕ} (hn : n ≠ 0) : value (canonicalFactors n) = n := by
  rw [value_eq]
  simp only [val,canonicalFactors,List.map_map]
  change (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n
  rw [← List.prod_toFinset _ (n.primeFactors.sort_nodup _), Finset.sort_toFinset]
  exact Nat.prod_factorization_pow_eq_self hn

private theorem inOrder_of_pairwise {fs : List Factor}
    (h : (primesOf fs).Pairwise (· < ·)) : inOrder fs = true := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    change (x.1 :: primesOf xs).Pairwise _ at h
    rw [List.pairwise_cons] at h
    simp only [inOrder,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun y hy => h.1 _ (List.mem_map_of_mem hy), ih h.2⟩

theorem canonicalFactors_allowed {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ n) : isAllowed (canonicalFactors n) = true := by
  simp only [isAllowed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · apply inOrder_of_pairwise
    simpa [primesOf,canonicalFactors,Function.comp_def] using n.primeFactors.sortedLT_sort.pairwise
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
    have hlt := mt (hprime.pow_dvd_iff_le_factorization hn).mpr (h p hprime)
    exact ⟨(isPrime_iff p).mpr hprime, hpos, by dsimp; omega⟩

/-- Existence of an accepted factor list is exactly the original OEIS
requirement that no prime p has its p-th power dividing n. -/
theorem allowed_factorization_iff (n : ℕ) (hn : n ≠ 0) :
    (∃ fs : List Factor, isAllowed fs = true ∧ value fs = n) ↔
    ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ n := by
  constructor
  · rintro ⟨fs,ha,he⟩ p hp
    have hpr (y) (hy : y ∈ fs) := (isPrime_iff _).mp ((allowed_parts ha).2 y hy).1
    rw [value_eq] at he
    rw [hp.pow_dvd_iff_le_factorization hn,← he,factorization_val hpr]
    exact Nat.not_le.mpr (exponent_lt ha hp)
  · intro h
    exact ⟨canonicalFactors n, canonicalFactors_allowed hn h, canonicalFactors_value hn⟩


private theorem exponent_mem {fs : List Factor} (ho : inOrder fs = true)
    {y : Factor} (hy : y ∈ fs) : exponent y.1 fs = y.2 := by
  induction fs with
  | nil => cases hy
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    simp only [inOrder,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ho
    rcases List.mem_cons.mp hy with rfl | ht
    · have hz := exponent_zero (p:=q) (fs:=xs) (fun y hy => by
        have hb : q < y.1 := ho.1 y hy
        omega)
      simp [exponent,hz]
    · have hq : q < y.1 := ho.1 y ht
      simp [exponent, hq.ne, ih ho.2 ht]

/-- Every permitted witness is the canonical list of actual prime exponents,
so the arithmetic tests never depend on a choice of factor list. -/
theorem eq_canonicalFactors {n : ℕ} {fs : List Factor}
    (ha : isAllowed fs = true) (he : value fs = n) : fs = canonicalFactors n := by
  rw [value_eq] at he
  obtain ⟨ho,hh⟩ := allowed_parts ha
  have hpr (y) (hy : y ∈ fs) := (isPrime_iff _).mp (hh y hy).1
  have hex (p : ℕ) : n.factorization p = exponent p fs := he ▸ factorization_val hpr p
  have hm (x : Factor) (hx : x ∈ fs) : n.factorization x.1 = x.2 :=
    (hex _).trans (exponent_mem ho hx)
  have hps : primesOf fs = n.primeFactors.sort := by
    apply ((ordered_primes ho).sortedLT).eq_of_mem_iff n.primeFactors.sortedLT_sort
    intro p
    rw [Finset.mem_sort (· ≤ ·)]
    change p ∈ primesOf fs ↔ p ∈ n.factorization.support
    rw [Finsupp.mem_support_iff,hex]
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      rw [exponent_mem ho hx]
      have := (hh _ hx).2.1
      omega
    · contrapose!
      intro hn
      apply exponent_zero
      intro x hx h
      exact hn (h ▸ (List.mem_map_of_mem hx : x.1 ∈ primesOf fs))
  unfold canonicalFactors
  rw [← hps]
  simp only [primesOf,List.map_map]
  conv_lhs => rw [← List.map_id fs]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext rfl (hm x hx).symm

/-- Literal prime-power-free version of the first sequence, evaluated on
the uniquely determined exponents from Mathlib's factorization. -/
theorem A401730_canonical (n : ℕ) (hn : n ≠ 0) :
    A401730 n ↔ (∀ p : ℕ, p.Prime → ¬ p^p ∣ n) ∧
      weight (canonicalFactors n) ∣ numerator (canonicalFactors n) := by
  constructor
  · rintro ⟨fs,ha,he,hw⟩
    exact ⟨(allowed_factorization_iff n hn).mp ⟨fs,ha,he⟩, eq_canonicalFactors ha he ▸ hw⟩
  · rintro ⟨hp,hw⟩
    exact ⟨canonicalFactors n,canonicalFactors_allowed hn hp,canonicalFactors_value hn,hw⟩

theorem A401732_canonical (n : ℕ) (hn : n ≠ 0) :
    A401732 n ↔ (∀ p : ℕ, p.Prime → ¬ p^p ∣ n) ∧
      weight (canonicalFactors n) = numerator (canonicalFactors n) := by
  constructor
  · rintro ⟨fs,ha,he,hw⟩
    exact ⟨(allowed_factorization_iff n hn).mp ⟨fs,ha,he⟩, eq_canonicalFactors ha he ▸ hw⟩
  · rintro ⟨hp,hw⟩
    exact ⟨canonicalFactors n,canonicalFactors_allowed hn hp,canonicalFactors_value hn,hw⟩

end KarttunenFirstDifference

namespace KarttunenFirstDifference

theorem prefix_of_table
    (ht : ∀ s ∈ Table.supports Table.primeData, Table.supportOk s = true) : PrefixClaim := by
  intro n hk
  have memberships (fs : List Factor) (ha : isAllowed fs = true) (hv : value fs = n)
      (hm : weight fs ∣ numerator fs) :
      n ∈ multiplePrefix ∧ (weight fs = numerator fs → n ∈ equalityPrefix) := by
    by_cases he : fs = []
    · subst fs
      have hn : n = 1 := hv.symm
      subst n
      exact ⟨by decide, fun _ => by decide⟩
    have hsize : value fs ≤ 627503752500625 := hv.trans_le hk
    have hc := ht _ (mem_prime_supports ha hsize hm)
    obtain ⟨hne,hrad,hwt⟩ := support_guard he ha hsize hm
    have hvisited : Table.visit (radical fs) (weightedPrimes fs) (radical fs) 0 0 = true := by
      rw [rad_weighted] at hrad hwt
      simpa [Table.supportOk, hne, rad_weighted, Nat.not_lt.mpr hrad, Nat.not_le.mpr hwt] using hc
    have hproduct : radical fs * Table.extra fs = n := (val_as_extra ha).trans hv
    have hp := Table.visit_sound fs (radical fs) (radical fs) 0 0
      (fun x hx => ((allowed_parts ha).2 x hx).2) (hproduct.trans_le hk) hvisited
    simp only [Nat.zero_add, hproduct, ← numerator_eq, ← weight_eq] at hp
    exact ⟨hp.1 hm,hp.2⟩
  constructor
  · refine ⟨?_,multiple_of_mem_prefix⟩
    rintro ⟨fs,ha,hv,hm⟩
    exact (memberships fs ha hv hm).1
  · refine ⟨?_,equal_of_mem_prefix⟩
    rintro ⟨fs,ha,hv,hm⟩
    exact (memberships fs ha hv (hm ▸ dvd_refl _)).2 hm

end KarttunenFirstDifference

/-! Kernel checks for all supports of the fourteen permitted primes. The first seven
choices split the evaluation into small independently checked branches. -/
namespace KarttunenFirstDifference.Table

set_option maxHeartbeats 0
set_option maxRecDepth 64000

private def upper : Support := [(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210)]

private theorem joinBranches {pre : Support} {x : Nat × Nat} {xs : Support}
    (a : forest pre xs = true) (b : forest (pre ++ [x]) xs = true) :
    forest pre (x :: xs) = true := by simp [forest, a, b]

private theorem s0000000 : forest [] upper = true := by decide +kernel
private theorem s0000001 : forest [(17,30030)] upper = true := by decide +kernel
private theorem s0000010 : forest [(13,2310)] upper = true := by decide +kernel
private theorem s0000011 : forest [(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0000100 : forest [(11,210)] upper = true := by decide +kernel
private theorem s0000101 : forest [(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0000110 : forest [(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0000111 : forest [(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0001000 : forest [(7,30)] upper = true := by decide +kernel
private theorem s0001001 : forest [(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s0001010 : forest [(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s0001011 : forest [(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0001100 : forest [(7,30),(11,210)] upper = true := by decide +kernel
private theorem s0001101 : forest [(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0001110 : forest [(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0001111 : forest [(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0010000 : forest [(5,6)] upper = true := by decide +kernel
private theorem s0010001 : forest [(5,6),(17,30030)] upper = true := by decide +kernel
private theorem s0010010 : forest [(5,6),(13,2310)] upper = true := by decide +kernel
private theorem s0010011 : forest [(5,6),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0010100 : forest [(5,6),(11,210)] upper = true := by decide +kernel
private theorem s0010101 : forest [(5,6),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0010110 : forest [(5,6),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0010111 : forest [(5,6),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0011000 : forest [(5,6),(7,30)] upper = true := by decide +kernel
private theorem s0011001 : forest [(5,6),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s0011010 : forest [(5,6),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s0011011 : forest [(5,6),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0011100 : forest [(5,6),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s0011101 : forest [(5,6),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0011110 : forest [(5,6),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0011111 : forest [(5,6),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0100000 : forest [(3,2)] upper = true := by decide +kernel
private theorem s0100001 : forest [(3,2),(17,30030)] upper = true := by decide +kernel
private theorem s0100010 : forest [(3,2),(13,2310)] upper = true := by decide +kernel
private theorem s0100011 : forest [(3,2),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0100100 : forest [(3,2),(11,210)] upper = true := by decide +kernel
private theorem s0100101 : forest [(3,2),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0100110 : forest [(3,2),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0100111 : forest [(3,2),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0101000 : forest [(3,2),(7,30)] upper = true := by decide +kernel
private theorem s0101001 : forest [(3,2),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s0101010 : forest [(3,2),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s0101011 : forest [(3,2),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0101100 : forest [(3,2),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s0101101 : forest [(3,2),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0101110 : forest [(3,2),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0101111 : forest [(3,2),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0110000 : forest [(3,2),(5,6)] upper = true := by decide +kernel
private theorem s0110001 : forest [(3,2),(5,6),(17,30030)] upper = true := by decide +kernel
private theorem s0110010 : forest [(3,2),(5,6),(13,2310)] upper = true := by decide +kernel
private theorem s0110011 : forest [(3,2),(5,6),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0110100 : forest [(3,2),(5,6),(11,210)] upper = true := by decide +kernel
private theorem s0110101 : forest [(3,2),(5,6),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0110110 : forest [(3,2),(5,6),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0110111 : forest [(3,2),(5,6),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0111000 : forest [(3,2),(5,6),(7,30)] upper = true := by decide +kernel
private theorem s0111001 : forest [(3,2),(5,6),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s0111010 : forest [(3,2),(5,6),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s0111011 : forest [(3,2),(5,6),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s0111100 : forest [(3,2),(5,6),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s0111101 : forest [(3,2),(5,6),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s0111110 : forest [(3,2),(5,6),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s0111111 : forest [(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1000000 : forest [(2,1)] upper = true := by decide +kernel
private theorem s1000001 : forest [(2,1),(17,30030)] upper = true := by decide +kernel
private theorem s1000010 : forest [(2,1),(13,2310)] upper = true := by decide +kernel
private theorem s1000011 : forest [(2,1),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1000100 : forest [(2,1),(11,210)] upper = true := by decide +kernel
private theorem s1000101 : forest [(2,1),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1000110 : forest [(2,1),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1000111 : forest [(2,1),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1001000 : forest [(2,1),(7,30)] upper = true := by decide +kernel
private theorem s1001001 : forest [(2,1),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s1001010 : forest [(2,1),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s1001011 : forest [(2,1),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1001100 : forest [(2,1),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s1001101 : forest [(2,1),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1001110 : forest [(2,1),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1001111 : forest [(2,1),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1010000 : forest [(2,1),(5,6)] upper = true := by decide +kernel
private theorem s1010001 : forest [(2,1),(5,6),(17,30030)] upper = true := by decide +kernel
private theorem s1010010 : forest [(2,1),(5,6),(13,2310)] upper = true := by decide +kernel
private theorem s1010011 : forest [(2,1),(5,6),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1010100 : forest [(2,1),(5,6),(11,210)] upper = true := by decide +kernel
private theorem s1010101 : forest [(2,1),(5,6),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1010110 : forest [(2,1),(5,6),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1010111 : forest [(2,1),(5,6),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1011000 : forest [(2,1),(5,6),(7,30)] upper = true := by decide +kernel
private theorem s1011001 : forest [(2,1),(5,6),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s1011010 : forest [(2,1),(5,6),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s1011011 : forest [(2,1),(5,6),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1011100 : forest [(2,1),(5,6),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s1011101 : forest [(2,1),(5,6),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1011110 : forest [(2,1),(5,6),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1011111 : forest [(2,1),(5,6),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1100000 : forest [(2,1),(3,2)] upper = true := by decide +kernel
private theorem s1100001 : forest [(2,1),(3,2),(17,30030)] upper = true := by decide +kernel
private theorem s1100010 : forest [(2,1),(3,2),(13,2310)] upper = true := by decide +kernel
private theorem s1100011 : forest [(2,1),(3,2),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1100100 : forest [(2,1),(3,2),(11,210)] upper = true := by decide +kernel
private theorem s1100101 : forest [(2,1),(3,2),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1100110 : forest [(2,1),(3,2),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1100111 : forest [(2,1),(3,2),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1101000 : forest [(2,1),(3,2),(7,30)] upper = true := by decide +kernel
private theorem s1101001 : forest [(2,1),(3,2),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s1101010 : forest [(2,1),(3,2),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s1101011 : forest [(2,1),(3,2),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1101100 : forest [(2,1),(3,2),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s1101101 : forest [(2,1),(3,2),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1101110 : forest [(2,1),(3,2),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1101111 : forest [(2,1),(3,2),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1110000 : forest [(2,1),(3,2),(5,6)] upper = true := by decide +kernel
private theorem s1110001 : forest [(2,1),(3,2),(5,6),(17,30030)] upper = true := by decide +kernel
private theorem s1110010 : forest [(2,1),(3,2),(5,6),(13,2310)] upper = true := by decide +kernel
private theorem s1110011 : forest [(2,1),(3,2),(5,6),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1110100 : forest [(2,1),(3,2),(5,6),(11,210)] upper = true := by decide +kernel
private theorem s1110101 : forest [(2,1),(3,2),(5,6),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1110110 : forest [(2,1),(3,2),(5,6),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1110111 : forest [(2,1),(3,2),(5,6),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1111000 : forest [(2,1),(3,2),(5,6),(7,30)] upper = true := by decide +kernel
private theorem s1111001 : forest [(2,1),(3,2),(5,6),(7,30),(17,30030)] upper = true := by decide +kernel
private theorem s1111010 : forest [(2,1),(3,2),(5,6),(7,30),(13,2310)] upper = true := by decide +kernel
private theorem s1111011 : forest [(2,1),(3,2),(5,6),(7,30),(13,2310),(17,30030)] upper = true := by decide +kernel
private theorem s1111100 : forest [(2,1),(3,2),(5,6),(7,30),(11,210)] upper = true := by decide +kernel
private theorem s1111101 : forest [(2,1),(3,2),(5,6),(7,30),(11,210),(17,30030)] upper = true := by decide +kernel
private theorem s1111110 : forest [(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310)] upper = true := by decide +kernel
private theorem s1111111 : forest [(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030)] upper = true := by decide +kernel

private theorem primeData_eq : primeData = [(2,1),(3,2),(5,6),(7,30),(11,210),(13,2310),(17,30030),(19,510510),(23,9699690),(29,223092870),(31,6469693230),(37,200560490130),(41,7420738134810),(43,304250263527210)] := by decide

theorem all_supports (s : Support) (hs : s ∈ supports primeData) : supportOk s = true := by
  have checked : forest [] primeData = true := by
    rw [primeData_eq]
    exact (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches s0000000 s0000001) (joinBranches s0000010 s0000011)) (joinBranches (joinBranches s0000100 s0000101) (joinBranches s0000110 s0000111))) (joinBranches (joinBranches (joinBranches s0001000 s0001001) (joinBranches s0001010 s0001011)) (joinBranches (joinBranches s0001100 s0001101) (joinBranches s0001110 s0001111)))) (joinBranches (joinBranches (joinBranches (joinBranches s0010000 s0010001) (joinBranches s0010010 s0010011)) (joinBranches (joinBranches s0010100 s0010101) (joinBranches s0010110 s0010111))) (joinBranches (joinBranches (joinBranches s0011000 s0011001) (joinBranches s0011010 s0011011)) (joinBranches (joinBranches s0011100 s0011101) (joinBranches s0011110 s0011111))))) (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches s0100000 s0100001) (joinBranches s0100010 s0100011)) (joinBranches (joinBranches s0100100 s0100101) (joinBranches s0100110 s0100111))) (joinBranches (joinBranches (joinBranches s0101000 s0101001) (joinBranches s0101010 s0101011)) (joinBranches (joinBranches s0101100 s0101101) (joinBranches s0101110 s0101111)))) (joinBranches (joinBranches (joinBranches (joinBranches s0110000 s0110001) (joinBranches s0110010 s0110011)) (joinBranches (joinBranches s0110100 s0110101) (joinBranches s0110110 s0110111))) (joinBranches (joinBranches (joinBranches s0111000 s0111001) (joinBranches s0111010 s0111011)) (joinBranches (joinBranches s0111100 s0111101) (joinBranches s0111110 s0111111)))))) (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches s1000000 s1000001) (joinBranches s1000010 s1000011)) (joinBranches (joinBranches s1000100 s1000101) (joinBranches s1000110 s1000111))) (joinBranches (joinBranches (joinBranches s1001000 s1001001) (joinBranches s1001010 s1001011)) (joinBranches (joinBranches s1001100 s1001101) (joinBranches s1001110 s1001111)))) (joinBranches (joinBranches (joinBranches (joinBranches s1010000 s1010001) (joinBranches s1010010 s1010011)) (joinBranches (joinBranches s1010100 s1010101) (joinBranches s1010110 s1010111))) (joinBranches (joinBranches (joinBranches s1011000 s1011001) (joinBranches s1011010 s1011011)) (joinBranches (joinBranches s1011100 s1011101) (joinBranches s1011110 s1011111))))) (joinBranches (joinBranches (joinBranches (joinBranches (joinBranches s1100000 s1100001) (joinBranches s1100010 s1100011)) (joinBranches (joinBranches s1100100 s1100101) (joinBranches s1100110 s1100111))) (joinBranches (joinBranches (joinBranches s1101000 s1101001) (joinBranches s1101010 s1101011)) (joinBranches (joinBranches s1101100 s1101101) (joinBranches s1101110 s1101111)))) (joinBranches (joinBranches (joinBranches (joinBranches s1110000 s1110001) (joinBranches s1110010 s1110011)) (joinBranches (joinBranches s1110100 s1110101) (joinBranches s1110110 s1110111))) (joinBranches (joinBranches (joinBranches s1111000 s1111001) (joinBranches s1111010 s1111011)) (joinBranches (joinBranches s1111100 s1111101) (joinBranches s1111110 s1111111)))))))
  exact forest_sound [] primeData s checked hs

end KarttunenFirstDifference.Table

/-! A401730 and A401732 are the increasing enumerations of two properties
of prime factorizations. The original OEIS entries count positions from 1;
Mathlib's `Nat.nth` counts from 0. -/

namespace KarttunenFirstDifference

/-- All and only the members of each sequence up to the published bound. -/
theorem complete_prefix : PrefixClaim :=
  prefix_of_table Table.all_supports

/-- The sequences agree at positions 1 through 9, and their tenth terms are
50,726,876,775,575 and 627,503,752,500,625, respectively. -/
theorem first_difference_at_ten :
    (∀ i < 9, Nat.nth A401730 i = Nat.nth A401732 i) ∧
    Nat.nth A401730 9 = 50726876775575 ∧
    Nat.nth A401732 9 = 627503752500625 :=
  ordered_terms_of_prefix complete_prefix

/-- A401730, using the original conditions: no prime p has p^p dividing n,
and the reduced rational numerator is a multiple of the primorial weight. -/
def oeisDivisible (n : ℕ) : Prop :=
  n ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ p^p ∣ n) ∧
    (primorialWeight (canonicalFactors n) : ℤ) ∣ (exponentQuotient (canonicalFactors n)).num

/-- A401732 uses the same prime and factorization conditions, and requires equality. -/
def oeisEqual (n : ℕ) : Prop :=
  n ≠ 0 ∧ (∀ p : ℕ, p.Prime → ¬ p^p ∣ n) ∧
    (primorialWeight (canonicalFactors n) : ℤ) = (exponentQuotient (canonicalFactors n)).num

theorem A401730_oeis (n : ℕ) : A401730 n ↔ oeisDivisible n := by
  by_cases hn : n = 0
  · subst n
    rw [(complete_prefix 0 (by decide)).1]
    simp [oeisDivisible,multiplePrefix]
  rw [A401730_canonical n hn]
  unfold oeisDivisible
  rw [and_iff_right hn]
  refine and_congr_right (fun h => ?_)
  have ha := canonicalFactors_allowed hn h
  rw [← weight_primorialWeight ha, ← numerator_rational ha]
  exact_mod_cast Iff.rfl

theorem A401732_oeis (n : ℕ) : A401732 n ↔ oeisEqual n := by
  by_cases hn : n = 0
  · subst n
    rw [(complete_prefix 0 (by decide)).2]
    simp [oeisEqual,equalityPrefix]
  rw [A401732_canonical n hn]
  unfold oeisEqual
  rw [and_iff_right hn]
  refine and_congr_right (fun h => ?_)
  have ha := canonicalFactors_allowed hn h
  rw [← weight_primorialWeight ha, ← numerator_rational ha]
  exact_mod_cast Iff.rfl

/-- Mathlib's increasing enumeration, with zero-based indexing, using the
canonical prime factorization, prime powers, primorials and Rat.num. -/
theorem first_difference_in_OEIS :
    (∀ i < 9, Nat.nth oeisDivisible i = Nat.nth oeisEqual i) ∧
    Nat.nth oeisDivisible 9 = 50726876775575 ∧
    Nat.nth oeisEqual 9 = 627503752500625 := by
  have hd : A401730 = oeisDivisible := funext (fun n => propext (A401730_oeis n))
  have he : A401732 = oeisEqual := funext (fun n => propext (A401732_oeis n))
  rw [← hd, ← he]
  exact first_difference_at_ten

end KarttunenFirstDifference

#print axioms KarttunenFirstDifference.complete_prefix
#print axioms KarttunenFirstDifference.first_difference_at_ten
#print axioms KarttunenFirstDifference.first_difference_in_OEIS
