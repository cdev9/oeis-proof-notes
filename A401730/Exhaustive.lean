import FirstDifference

/-! Execute the finite calculation after applying the prime cutoff from the
written proof. The coverage argument for that reduction is still informal. -/
namespace KarttunenFirstDifference.Search

def cutoff : Nat := 627503752500625

structure Result where
  k : Nat
  u : Nat
  v : Nat
  deriving Repr

structure Tally where
  leafCount : Nat
  hits : List Result

def Tally.add (a b : Tally) : Tally :=
  ⟨a.leafCount + b.leafCount, a.hits ++ b.hits⟩

abbrev Support := List (Nat × Nat)

def visit (radical : Nat) (support : Support) (k u v : Nat) : Tally :=
  match support with
  | [] =>
    if u % v == 0 then ⟨1, [⟨k, u, v⟩]⟩ else ⟨1, []⟩
  | (p, w) :: rest =>
    let choices := (List.range (p - 1)).takeWhile (fun d => decide (k * p^d ≤ cutoff))
    choices.foldl (fun total d =>
      let e := d + 1
      let child := visit radical rest (k * p^d) (u + e * (radical / p)) (v + e * w)
      total.add child) (⟨0, []⟩ : Tally)

def supports (xs : Support) : List Support :=
  xs.foldr (fun x acc => acc ++ acc.map (fun rest => x :: rest)) [[]]

def allowed (s : Support) : Bool :=
  let radical := s.foldl (fun a x => a*x.1) 1
  let leastWeight := s.foldl (fun a x => a+x.2) 0
  !s.isEmpty && decide (radical ≤ cutoff ∧ leastWeight < s.length * radical)

def primeData : Support :=
  ((List.range 44).filter isPrime).map (fun p => (p, primorialBelow p))

def sameEntries (observed wanted : List Nat) : Bool :=
  observed.length == wanted.length && wanted.all (fun n => observed.contains n)

def run : IO Unit := do
  let primes := primeData
  let allRadical := primes.foldl (fun a x => a * x.1) 1
  unless primes.length == 14 && decide (13 * cutoff < allRadical) do
    throw (IO.userError "the fourteen-prime cutoff bound failed")
  let possible := (supports primes).filter allowed
  let tally := possible.foldl (fun total s =>
    let radical := s.foldl (fun a x => a * x.1) 1
    total.add (visit radical s radical 0 0)) (⟨0, []⟩ : Tally)
  let allHits := (⟨1, 0, 0⟩ : Result) :: tally.hits
  let multiples := allHits.map Result.k
  let equals := (allHits.filter (fun row => row.u == row.v)).map Result.k
  unless possible.length == 556 && tally.leafCount == 296885 &&
      sameEntries multiples multiplePrefix && sameEntries equals equalityPrefix do
    throw (IO.userError "the full enumeration disagrees with the published certificate")
  IO.println s!"{possible.length} supports, {tally.leafCount} exponent vectors, {multiples.length} divisible, {equals.length} equal."

end KarttunenFirstDifference.Search

def main : IO Unit := KarttunenFirstDifference.Search.run
