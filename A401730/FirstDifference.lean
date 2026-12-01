import Std

/-! Arithmetic witnesses and exact prefix claim for OEIS A401730 and A401732.
The theorem below checks the table. Completeness of the prefixes is a
separate assertion defined by PrefixClaim and is not proved here. -/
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

#print axioms KarttunenFirstDifference.listed_factorizations
#print axioms KarttunenFirstDifference.smaller_witness
#print axioms KarttunenFirstDifference.larger_witness
