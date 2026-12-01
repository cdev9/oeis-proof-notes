import Std

/-! Finite checks for two explicitly defined composition counts, the polynomial
identity used after clearing denominators, and the finite telescoping step.
The correspondence of the summands with generating functions for the two
composition classes is established in the written note. -/
namespace UnimodalCheck

def positiveComps : Nat → List (List Nat)
  | 0 => [[1]]
  | k+1 =>
    let prev := positiveComps k
    prev.map (fun xs => 1 :: xs) ++
      prev.map (fun xs => match xs with | [] => [] | h :: t => (h+1) :: t)

def comps : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => positiveComps k

def unimodalFrom : Bool → List Nat → Bool
  | _, [] => true
  | _, [_] => true
  | falling, a :: b :: t =>
    !(falling && decide (a < b)) &&
      unimodalFrom (falling || decide (b < a)) (b :: t)

def alternateDecreasing : List Nat → Bool
  | a :: b :: c :: t => decide (c ≤ a) && alternateDecreasing (b :: c :: t)
  | _ => true

def U (n : Nat) : Nat := ((comps n).filter (unimodalFrom false)).length
def B (n : Nat) : Nat := ((comps n).filter alternateDecreasing).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bounded_counts :
    (List.range 9).all (fun i => decide (U (i+2) = U (i+1) + B (i+1))) = true := by
  decide

theorem numerator (a b : Int) :
    a * (1 - (1-a)*(1-b)) = a*a*(1-b) + a*b := by
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc] <;> omega

def partialTotal (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => partialTotal f k + f k

theorem telescope (p q b : Nat → Nat) (emptyPeak : q 0 = 0)
    (bands : ∀ k, p k + b k = q (k+1)) (t : Nat) :
    partialTotal p t + partialTotal b t = partialTotal q (t+1) := by
  induction t with
  | zero => simp [partialTotal, emptyPeak]
  | succ t ih =>
    change (partialTotal p t + p t) + (partialTotal b t + b t) = partialTotal q (t+1) + q (t+1)
    have h := bands t
    omega

def addCoin (v : Nat → Nat) (c : Nat) (n : Nat) : Nat :=
  if h : c+1 ≤ n then v n + addCoin v c (n-(c+1)) else v n
termination_by n
decreasing_by omega

def extI (f : Nat → Nat) (t : Int) : Nat :=
  if t < 0 then 0 else f t.toNat

theorem coin_peel (v : Nat → Nat) (c : Nat) (t : Int) :
    extI (addCoin v c) t = extI v t + extI (addCoin v c) (t-(c : Int)-1) := by
  by_cases before : t < 0
  · have prev : t-(c : Int)-1 < 0 := by omega
    simp [extI, before, prev]
  · by_cases prev : t-(c : Int)-1 < 0
    · have miss : ¬ c+1 ≤ t.toNat := by omega
      simp only [extI, if_neg before, if_pos prev, Nat.add_zero]
      rw [addCoin]
      simp [miss]
    · have fits : c+1 ≤ t.toNat := by omega
      have index : (t-(c : Int)-1).toNat = t.toNat - (c+1) := by omega
      simp only [extI, if_neg before, if_neg prev, index]
      rw [addCoin]
      simp [fits]

-- Two independent copies of the denominations 1,...,k.
def evenP : Nat → Nat → Nat
  | 0 => fun n => if n = 0 then 1 else 0
  | k+1 => addCoin (addCoin (evenP k) k) k

-- One additional copy of the denomination k+1.
def oddP (k : Nat) : Nat → Nat := addCoin (evenP k) k

def peak (m : Int) : Nat → Nat
  | 0 => 0
  | k+1 => extI (oddP k) (m-(k : Int)-1)

def band (m : Int) (k : Nat) : Nat :=
  extI (evenP k) (m-(k : Int)-k) + extI (oddP k) (m-(k : Int)-k-1)

theorem peak_band_identity (m : Int) (k : Nat) :
    peak m k + band m k = peak (m+1) (k+1) := by
  cases k with
  | zero =>
    change 0 + (extI (evenP 0) (m-0-0) + extI (oddP 0) (m-0-0-1)) =
      extI (oddP 0) (m+1-0-1)
    have e : m+1-0-1 = m := by omega
    rw [e]
    simpa [oddP] using (coin_peel (evenP 0) 0 m).symm
  | succ k =>
    let t : Int := m-(k : Int)-1
    have right : extI (oddP (k+1)) t = extI (evenP (k+1)) t +
        extI (oddP (k+1)) (t-((k+1 : Nat) : Int)-1) :=
      coin_peel (evenP (k+1)) (k+1) t
    have left : extI (evenP (k+1)) t = extI (oddP k) t +
        extI (evenP (k+1)) (t-(k : Int)-1) :=
      coin_peel (oddP k) k t
    have e1 : m-((k+1 : Nat) : Int)-((k+1 : Nat) : Int) = t-(k : Int)-1 := by
      dsimp [t]
      omega
    have e2 : m-((k+1 : Nat) : Int)-((k+1 : Nat) : Int)-1 =
        t-((k+1 : Nat) : Int)-1 := by
      dsimp [t]
      omega
    have e3 : m+1-((k+1 : Nat) : Int)-1 = t := by
      dsimp [t]
      omega
    change extI (oddP k) t + (extI (evenP (k+1)) (m-((k+1 : Nat) : Int)-((k+1 : Nat) : Int)) +
      extI (oddP (k+1)) (m-((k+1 : Nat) : Int)-((k+1 : Nat) : Int)-1)) =
      extI (oddP (k+1)) (m+1-((k+1 : Nat) : Int)-1)
    rw [e2, e1, e3]
    omega

def coefficientU (m : Nat) : Nat := partialTotal (peak (m : Int)) (m+1)
def coefficientB (m : Nat) : Nat := partialTotal (band (m : Int)) (m+1)

-- The two coefficient sequences are represented by the partition products.
-- Their identification with arbitrary composition counts is in the note.
theorem all_coefficient_degrees (m : Nat) :
    coefficientU (m+1) = coefficientU m + coefficientB m := by
  change partialTotal (peak (((m+1 : Nat) : Int))) ((m+1)+1) =
    partialTotal (peak (m : Int)) (m+1) + partialTotal (band (m : Int)) (m+1)
  have shift : ((m+1 : Nat) : Int) = (m : Int)+1 := by omega
  rw [shift]
  exact (telescope (peak (m : Int)) (peak ((m : Int)+1)) (band (m : Int))
    rfl (peak_band_identity (m : Int)) (m+1)).symm

end UnimodalCheck

#print axioms UnimodalCheck.bounded_counts
#print axioms UnimodalCheck.numerator
#print axioms UnimodalCheck.telescope

#print axioms UnimodalCheck.all_coefficient_degrees
