import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealInduction
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.SeedKinds
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/- Proof sketch. `hall := good_all (S := 1) hA le_rfl hJ` (FlagPaths/RealInduction.lean:45).
`rcases he` into the four kinds, `subst`, `simp only [RateExpression.eval]`.
Logarithm `j`: `((hall j).exp_le.and (Tail.start_ge (tendsto_startOf V) c)).mono`:
`c < u ≤ exp u ≤ pathLog` (`Real.add_one_le_exp`). Speed `j`: also `(hall j).growth`
(`pathLog/2 ≤ deriv pathLog = rate j`, `FreePath.rate` is `deriv referenceLog`) and
`Tail.start_ge … (2 * |c|)`. Logarithm gap: `(hall i).gap_large j hij c` (`gapFun`, `ring`).
Rate gap: `(hall i).gap_large j hij (2 * c)` and `(hall i).gap_growth j hij`, with
`deriv (gapFun V q i j) u = rate i u - rate j u` (`deriv_sub`, differentiability from
`referenceLog_smooth`). -/
/-- Seed comparisons are uniformly large on the full estimate ranges of a tail of
controlled variations. -/
theorem standardKind_tail_large {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) (hA : Saturated A)
    (hJ : 1 ≤ J) {e : RateExpression m} (he : StandardKind e) (c : ℝ) :
    Tail (startOf V) (fun q u => c ≤ e.eval (V.path q) u) := by
  have hall : ∀ i : Fin m, Good V 1 i :=
    good_all (V := V) (S := 1) hA le_rfl hJ
  change (∃ j, e = .logarithm j) ∨ (∃ j, e = .speed j) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∨
    ∃ i j : Fin m, i < j ∧ e = .add (.speed i) (.mul (.constant (-1)) (.speed j)) at he
  rcases he with hlog | hrest
  · rcases hlog with ⟨j, rfl⟩
    refine ((hall j).exp_le.and (Tail.start_ge (tendsto_startOf V) c)).mono ?_
    intro q u hu ⟨hexp, huc⟩
    change c ≤ pathLog V q j u
    have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    linarith
  · rcases hrest with hspeed | hrest
    · rcases hspeed with ⟨j, rfl⟩
      refine (((hall j).growth.and (hall j).exp_le).and
        (Tail.start_ge (tendsto_startOf V) (2 * |c|))).mono ?_
      intro q u hu ⟨⟨hgrowth, hexp⟩, hu_large⟩
      change pathLog V q j u / 2 ≤ deriv (pathLog V q j) u at hgrowth
      change Real.exp u ≤ pathLog V q j u at hexp
      have hu_exp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      change c ≤ deriv (pathLog V q j) u
      linarith [le_abs_self c]
    · rcases hrest with hgap | hrest
      · rcases hgap with ⟨i, j, hij, rfl⟩
        exact ((hall i).gap_large j hij c).mono fun q u hu hgap => by
          change c ≤ (V.path q).referenceLog i u +
            (-1) * (V.path q).referenceLog j u
          change c ≤ (V.path q).referenceLog i u - (V.path q).referenceLog j u at hgap
          linarith
      · rcases hrest with ⟨i, j, hij, rfl⟩
        have hlarge := (hall i).gap_large j hij (2 * c)
        have hgrowth := (hall i).gap_growth j hij
        refine (hlarge.and hgrowth).mono ?_
        intro q u hu ⟨hlarge, hgrowth⟩
        change c ≤ deriv ((V.path q).referenceLog i) u +
          (-1) * deriv ((V.path q).referenceLog j) u
        change 2 * c ≤ (V.path q).referenceLog i u - (V.path q).referenceLog j u at hlarge
        change ((V.path q).referenceLog i u - (V.path q).referenceLog j u) / 2 ≤
          deriv (gapFun V q i j) u at hgrowth
        have hderiv := deriv_gapFun (V := V) q i j u
        have hderiv' : deriv (gapFun V q i j) u =
            deriv ((V.path q).referenceLog i) u - deriv ((V.path q).referenceLog j) u := by
          simpa only [pathLog] using hderiv
        rw [hderiv'] at hgrowth
        linarith

end Hilbert16.OneRateLayers.PathSupply
