import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixedPath
/-!
# Finite families of explicit damped additive rooms

Below the explicit library room `κ` of the damped additive models, a room
with amplitude `min (κ D) (budget D)` times the radii and a large threshold
carries the library. For a sign `σ`, the closure of the realized ordinary
blocks of a root branch is compact; finitely many parameter balls of such
rooms centred near realized blocks cover the realized blocks.
Source: 06-additive.tex:11–15,410–430; 10-terminal.tex:76–80,316–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

/-- The explicit amplitude fraction below a library room `κ`. -/
def addLowFrac (κ : AdditiveARoomData → ℝ) (D : AdditiveARoomData) : ℝ :=
  min (κ D) (addBudget D)

theorem addLowFrac_pos (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D) (D : AdditiveARoomData) :
    0 < addLowFrac κ D :=
  lt_min (hκ D) (addBudget_pos D)

namespace AddRoom

/-- The explicit room of a spec below a library room `κ`, with threshold `thr`. -/
def ofLow (S : AdditiveASpec) (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D) (thr : ℝ)
    (hthr : 1 < thr) : AddRoom S where
  thr := thr
  amp := addLowFrac κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius
  pSlack := min (κ (additiveARoomData S) * S.parameterRadius) (S.parameterRadius / 2)
  thr_large := hthr
  amp_pos := mul_pos (addLowFrac_pos κ hκ _)
    (lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive)
  amp_le := mul_le_mul_of_nonneg_right (min_le_right _ _)
    (lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive).le
  pSlack_pos := lt_min (mul_pos (hκ _) S.parameterRadius_positive)
    (by linarith [S.parameterRadius_positive])
  pSlack_small := (min_le_right _ _).trans_lt (by linarith [S.parameterRadius_positive])

end AddRoom

/-- Explicit rooms with large thresholds carry the library. -/
theorem add_low_library (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D)
    (hlib : AdditiveExplicitLibrary κ) (S : AdditiveASpec) :
    ∃ thr₀ : ℝ, 1 < thr₀ ∧ ∀ thr (h1 : 1 < thr), thr₀ ≤ thr →
      Nonempty (RetestablePrimitiveLibrary
        (.additiveA S (AddRoom.ofLow S κ hκ thr h1).certificate)) := by
  obtain ⟨L, A', P', B, hBa, hBp, hB⟩ := hlib S
  refine ⟨max 2 B.threshold, by have := le_max_left 2 B.threshold; linarith, fun thr h1 hthr => ?_⟩
  refine hB _ _ _ ⟨(le_max_right _ _).trans hthr, ?_, ?_⟩
  · show addLowFrac κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤
      B.amplitude
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_) hBa
    exact (lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive).le
  · exact (min_le_left _ _).trans hBp

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The realized ordinary blocks of a branch. -/
def physOrdA (Fm : SimpleNonzeroForm N) : Set (Space N.factor.ordinaryCount) :=
  {ω | ∃ x ∈ Fm.supp, ω = N.factor.ordinary (fun i => x (Fin.castAdd 2 i))}

theorem physOrdA_closure_compact (Fm : SimpleNonzeroForm N) :
    IsCompact (closure (physOrdA Fm)) := by
  obtain ⟨K, hK, -, hphys⟩ := Fm.phys_dom
  have hc : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argOrd w) := continuous_pi fun i => continuous_apply _
  have hKω : IsCompact ((fun w => argOrd w) '' K) := hK.image hc
  refine hKω.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hKω.isClosed
  rintro ω ⟨x, hx, rfl⟩
  exact ⟨_, hphys x hx, argOrd_boxArg _ _⟩

/-- A finite family of explicit damped additive rooms with libraries covering
the realized ordinary blocks, for one sign. -/
structure AddFamily (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (σ : ℝ)
    (hσ : σ = -1 ∨ σ = 1) where
  count : ℕ
  ω0 : Fin count → Space N.factor.ordinaryCount
  hω0 : ∀ q, ∃ x ∈ Fm.supp,
    ‖ω0 q - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2
  M : ∀ q, AddRoom (nonzeroAddSpec Fm hlam σ hσ (ω0 q) (hω0 q))
  lib : ∀ q, RetestablePrimitiveLibrary (.additiveA (nonzeroAddSpec Fm hlam σ hσ (ω0 q) (hω0 q))
    (M q).certificate)
  cover : ∀ x ∈ Fm.supp, ∃ q,
    ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω0 q‖ < (M q).pSlack

/-- The explicit amplitude of the rooms of a branch. -/
def addAmpOf (κ : AdditiveARoomData → ℝ) (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (σ : ℝ) : ℝ :=
  addLowFrac κ (nonzeroRoomData N hlam σ (Fm.remA.bound / (Fm.radius / 2))) *
    min (min 1 (Fm.radius / 2)) (Fm.radius / 2)

theorem exists_addFamily (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D)
    (hlib : AdditiveExplicitLibrary κ) (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
    ∃ Fa : AddFamily Fm hlam σ hσ, ∀ q, (Fa.M q).amp = addAmpOf κ Fm hlam σ := by
  classical
  have hnear : ∀ ω0 ∈ closure (physOrdA Fm), ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2 := by
    intro ω0 hω0
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hω0 (Fm.radius / 2)
      (by linarith [Fm.radius_positive])
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [← dist_eq_norm]; exact hdist⟩
  choose thr hthr hthrlib using fun ω0 (h : ω0 ∈ closure (physOrdA Fm)) =>
    add_low_library κ hκ hlib (nonzeroAddSpec Fm hlam σ hσ ω0 (hnear ω0 h))
  set M : ∀ ω0 (h : ω0 ∈ closure (physOrdA Fm)),
      AddRoom (nonzeroAddSpec Fm hlam σ hσ ω0 (hnear ω0 h)) :=
    fun ω0 h => AddRoom.ofLow _ κ hκ (thr ω0 h) (hthr ω0 h) with hMdef
  set U : ∀ ω0 ∈ closure (physOrdA Fm), Set (Space N.factor.ordinaryCount) :=
    fun ω0 h => ball ω0 (M ω0 h).pSlack with hU
  have hUn : ∀ ω0 (h : ω0 ∈ closure (physOrdA Fm)), U ω0 h ∈ 𝓝 ω0 :=
    fun ω0 h => ball_mem_nhds _ (M ω0 h).pSlack_pos
  obtain ⟨t, ht⟩ := (physOrdA_closure_compact Fm).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    ω0 := fun q => (e.symm q).1.1
    hω0 := fun q => hnear _ (e.symm q).1.2
    M := fun q => M _ (e.symm q).1.2
    lib := fun q => Classical.choice (hthrlib _ (e.symm q).1.2 _ _ le_rfl)
    cover := fun x hx => ?_ }, fun q => rfl⟩
  have hxω : N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) ∈ closure (physOrdA Fm) :=
    subset_closure ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.mp (ht hxω)
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  generalize hy : e.symm (e ⟨y, hyt⟩) = z
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  simpa [hU, mem_ball, dist_eq_norm] using hcy

end Hilbert16.BoxKernels
