-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.FishburnTenSeven.FishburnTenSeven

namespace EggeFishburnTenSeven

open D5.S3.Combinatorics

private theorem occurs_iff (pattern p : List ℕ) :
    Occurs pattern p ↔ Nonnesting.NonnestingDefs.Occurs pattern p := by
  simp [Occurs, Nonnesting.NonnestingDefs.Occurs, Nonnesting.NonnestingDefs.letters,
    ArrowWilfDefs.Contains]

private theorem avoiders_eq (n : ℕ) (patterns : List (List ℕ)) :
    avoiders n patterns = Fishburn.FishburnDefs.avoiders n patterns := by
  ext p
  simp only [avoiders, Fishburn.FishburnDefs.avoiders, Set.mem_ofPred_eq, IsFishburn,
    Fishburn.FishburnDefs.IsFishburn, occurs_iff]

theorem target_iff_claim107 :
    wishpool_target_prop ↔ FishburnTenSeven.FishburnTenSevenDefs.claim107 := by
  unfold wishpool_target_prop FishburnTenSeven.FishburnTenSevenDefs.claim107
  simp only [avoiders_eq]
  constructor
  · intro target n hn
    obtain ⟨hab, hbc, hc⟩ := target n hn
    exact ⟨hab.trans (hbc.trans hc), hbc.trans hc, hc⟩
  · intro claim n hn
    obtain ⟨ha, hb, hc⟩ := claim n hn
    exact ⟨ha.trans hb.symm, hb.trans hc.symm, hc⟩

end EggeFishburnTenSeven

theorem wishpool_solution : wishpool_target_prop :=
  EggeFishburnTenSeven.target_iff_claim107.mpr
    D5.S3.Combinatorics.FishburnTenSeven.FishburnTenSeven.result
