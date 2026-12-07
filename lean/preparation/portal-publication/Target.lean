import Mathlib.Data.Set.Card
import Mathlib.Data.List.Range
import Mathlib.Data.List.GetD

/-- Adjacent positions `i, i+1` followed by position `j` cannot form
`p[i] = p[j] + 1 < p[i+1]`. Indices start at zero. -/
def EggeFishburnTenSeven.IsFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- A classical pattern occurs if replacing its ranks by increasing values
gives a subsequence. The largest entry of the pattern is its largest rank. -/
def EggeFishburnTenSeven.Occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ values : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → values r < values (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → values r ∈ p) ∧
    (pattern.map values).Sublist p

/-- Fishburn permutations of `1, …, n` that avoid every listed pattern. -/
def EggeFishburnTenSeven.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburnTenSeven.IsFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnTenSeven.Occurs pattern p}

/-- Eric S. Egge, arXiv:2208.01484v1, §10, Conjecture 10.7. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let a := (EggeFishburnTenSeven.avoiders n [[1, 3, 2, 4], [2, 1, 4, 3], [1, 4, 2, 3]]).ncard
    let b := (EggeFishburnTenSeven.avoiders n [[1, 3, 2, 4], [2, 1, 4, 3], [3, 1, 2, 4]]).ncard
    let c := (EggeFishburnTenSeven.avoiders n [[1, 3, 2, 4], [1, 4, 2, 3], [3, 1, 2, 4]]).ncard
    a = b ∧ b = c ∧ c = 2 ^ n - n
