import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.GoodUnique
/-! # Good contours of a later contour setup lie above those of an earlier geometry -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours

/-- On the same path and with the same band determination, the good contour of a contour setup
with a margin at most that of an earlier angular geometry lies at or above the earlier good
contour, and on it when the margins agree.

Proof sketch. `good_contour_facts G₀ (D := fun _ _ => D₀) hd sign j hu₀ he₀`
(PathSupply/GoodUnique.lean:29) gives `0 < g₀ < π/Λ_j`, `0 < θ(g₀) < π/2` and
`cos θ(g₀) = ε₀/Λ_j`, with `g₀ = (G₀.room sign j).good u` and `θ = th D₀ sign j u`.
`T.lroot_spec sign j 0 hu` (FlagContours/Room.lean:195) gives `0 < g' < 2/Λ_j` and
`θ(g') = arccos (T.level j 0 u) = arccos (T.ε j / Λ_j)` for `g' = T.good sign j u` (`Setup.good`
is `T.lroot sign j 0`, `Setup.level j 0 u = T.ε j / P.rate j u`, both by `rfl`).
Hence `θ(g₀) = arccos (ε₀/Λ_j)` (`Real.arccos_cos` with `0 ≤ θ(g₀) ≤ π`), and `T.ε j ≤ ε₀` gives
`θ(g₀) ≤ θ(g')` (`Real.arccos` is antitone on `[-1, 1]`, `Real.arccos_le_arccos`; both arguments
lie in `(0, 1]` since `0 < ε ≤ 1/2` and `Λ_j ≥ 50`, `T.rate_ge_50 hu j`). The phase is strictly
increasing on `Ioo (-(width/Λ_j)) (width/Λ_j)` (`th_strictMonoOn H sign le_rfl (T.start_lt hu)`
with `H.error.value u ≤ 1/100 < 1`, `(T.reg hu).err`), which contains `g₀` and `g'`
(`π < 4 ≤ width`, `T.hw`, `Real.pi_lt_four`). So `g₀ ≤ g'` (`StrictMonoOn.le_iff_le`), and equal
margins give equal phases, hence `g₀ = g'` (`StrictMonoOn.injOn`). -/
theorem good_old_le_setup {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D₀ : BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P (fun _ _ => D₀) N width start} (T : Setup H)
    (G₀ : AngularGeometry P) (hd : ∀ sign j, G₀.determination sign j = D₀)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) (hu₀ : G₀.commonStart < u)
    (he₀ : G₀.error.value u ≤ 1 / 2) (hε : T.ε j ≤ G₀.epsilon j) :
    (G₀.room sign j).good u ≤ T.good sign j u ∧
      (T.ε j = G₀.epsilon j → (G₀.room sign j).good u = T.good sign j u) := by
  obtain ⟨hg₀, hg₀Λ, hθ₀pos, hθ₀lt, hcos₀⟩ :=
    good_contour_facts G₀ (D := fun _ _ => D₀) hd sign j hu₀ he₀
  obtain ⟨hgT0, hgT1, hθT⟩ : 0 < T.good sign j u ∧ T.good sign j u < 2 / P.rate j u ∧
      th D₀ sign j u (T.good sign j u) = Real.arccos (T.ε j / P.rate j u) :=
    T.lroot_spec sign j 0 hu
  have hΛ50 : 50 ≤ P.rate j u := T.rate_ge_50 hu j
  have hΛpos : 0 < P.rate j u := by linarith
  have hwpos : 0 < width / P.rate j u := div_pos (by linarith [T.hw]) hΛpos
  have hw2 : 2 / P.rate j u < width / P.rate j u :=
    div_lt_div_of_pos_right (by linarith [T.hw]) hΛpos
  have hwpi : Real.pi / P.rate j u < width / P.rate j u :=
    div_lt_div_of_pos_right (by linarith [Real.pi_lt_four, T.hw]) hΛpos
  have hθ₀le : th D₀ sign j u ((G₀.room sign j).good u) ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hA : th D₀ sign j u ((G₀.room sign j).good u) =
      Real.arccos (G₀.epsilon j / P.rate j u) := by
    rw [← hcos₀]
    exact (Real.arccos_cos hθ₀pos.le hθ₀le).symm
  have hanti : Real.arccos (G₀.epsilon j / P.rate j u) ≤
      Real.arccos (T.ε j / P.rate j u) :=
    Real.arccos_le_arccos (div_le_div_of_nonneg_right hε hΛpos.le)
  have hmono := th_strictMonoOn H sign (le_refl j) (T.start_lt hu)
    (by linarith [(T.reg hu).err])
  have hmem₀ : (G₀.room sign j).good u ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨by linarith, by linarith⟩
  have hmemT : T.good sign j u ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨by linarith, by linarith⟩
  refine ⟨?_, fun heq => ?_⟩
  · have hle : th D₀ sign j u ((G₀.room sign j).good u) ≤
        th D₀ sign j u (T.good sign j u) := by
      rw [hA, hθT]; exact hanti
    exact (hmono.le_iff_le hmem₀ hmemT).1 hle
  · have hθeq : th D₀ sign j u ((G₀.room sign j).good u) =
        th D₀ sign j u (T.good sign j u) := by
      rw [hA, hθT, heq]
    exact hmono.injOn hmem₀ hmemT hθeq

end Hilbert16.OneRateLayers.PathSupply
