import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

def ChaudharyKhandelwalKb.generated (p q d : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({p, q, d} : Set ℕ)

open ChaudharyKhandelwalKb

/-- The number of nonempty intervals within the hole positions of one block. -/
def ChaudharyKhandelwalKb.intervalCount (d : ℕ) (hole : ℕ → Prop)
    [DecidablePred hole] : ℕ :=
  (((Finset.Ico 1 d).product (Finset.Ico 1 d)).filter fun endpoints =>
    endpoints.1 ≤ endpoints.2 ∧
      (∀ s ∈ Finset.Icc endpoints.1 endpoints.2, hole s)).card

/-- The source count βᵢ for i ≥ 1, expressed by membership in S₁. -/
noncomputable def ChaudharyKhandelwalKb.leftCount (a b k i : ℕ) : ℕ := by
  classical
  let d := k * b
  exact intervalCount d (fun s => i * d - s ∉ generated a b d)

/-- The source count γⱼ for j ≥ 0, expressed by membership in S₂. -/
noncomputable def ChaudharyKhandelwalKb.rightCount (a b k j : ℕ) : ℕ := by
  classical
  let d := k * b
  exact intervalCount d (fun s => j * d + s ∉ generated (d - a) (d - b) d)

/-- Test whether the rectangle supplies a representative no larger than n in its residue. -/
def ChaudharyKhandelwalKb.hasRepresentative (b k p q n : ℕ) : Bool :=
  let d := k * b
  (List.range b).any fun x =>
    (List.range k).any fun y =>
      let w := p * x + q * y
      decide (w % d = n % d ∧ w ≤ n)

/-- Combine both streams of counts and sort the positive terms with multiplicity. -/
def ChaudharyKhandelwalKb.positiveSpectrum (limit : ℕ) (left right : ℕ → ℕ) : List ℕ :=
  let counts := ((List.range (limit - 1)).map fun i => left (i + 1)) ++
    (List.range limit).map right
  (counts.filter (fun n => 0 < n)).mergeSort (· ≥ ·)

/-- The finite computation from a, b and k alone. The list is padded by zeros in the spectrum. -/
def ChaudharyKhandelwalKb.evaluate (a b k : ℕ) : List ℕ :=
  let d := k * b
  positiveSpectrum (b + k - 2)
    (fun i => intervalCount d (fun s => hasRepresentative b k a b (i * d - s) = false))
    (fun j => intervalCount d (fun s => hasRepresentative b k (d - a) (d - b) (j * d + s) = false))

/-- Chaudhary and Khandelwal, arXiv:2611.33046v1, §8(2), for the named family at d = kb. -/
def wishpool_target_prop : Prop :=
  ∀ a b k : ℕ, 0 < a → a < b → Nat.Coprime a b → 3 ≤ k →
    let limit := b + k - 2
    (∀ i : ℕ, limit ≤ i → leftCount a b k i = 0) ∧
    (∀ j : ℕ, limit ≤ j → rightCount a b k j = 0) ∧
    evaluate a b k = positiveSpectrum limit (leftCount a b k) (rightCount a b k)
