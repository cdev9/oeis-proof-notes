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

end UnimodalCheck

#print axioms UnimodalCheck.bounded_counts
#print axioms UnimodalCheck.numerator
#print axioms UnimodalCheck.telescope
