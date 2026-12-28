import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibraryFamilyExplicit
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.ToLibrary
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableRealField
/-!
# Finite families of explicit stable rooms

Every explicit stable spec has a library whose input room is a fixed fraction
`κ` of the state radius, `κ` depending only on the room data. A room with
input amplitude below that fraction, a threshold above the library's and a
parameter slack below the library's carries the library. The parameter points
of the passages of a branch lie in a compact zone; finitely many slack balls
of rooms centred in the zone cover it.
Source: 07-regular.tex:41–45,305–332; 10-terminal.tex:76–80,331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalModels
  Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

/-- The stable library family with explicit input rooms `κ`. -/
def StableExplicitLibrary (κ : StableRoomData → ℝ) : Prop :=
  ∀ S : StableSpec, ∃ N : StableFormalNormalization S, ∃ B : StableLibrarySize N,
    κ (stableRoomData S) * S.stateRadius ≤ B.inputRadius ∧
    ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
      B.Compatible C → Nonempty (EveryColumnPrimitiveLibrary (.stable S C))

theorem exists_stable_explicit_library :
    ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧ StableExplicitLibrary κ :=
  Elimination.stable_library_family_explicit

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The explicit input amplitude of the stable rooms of a branch. -/
def stAmpOf (κ : StableRoomData → ℝ) (Fm : SimpleNonzeroForm N) : ℝ :=
  min (κ (nzStRoomData Fm)) (1 / 64) * min 1 (Fm.radius / 2)

theorem stAmpOf_pos (κ : StableRoomData → ℝ) (hκ : ∀ D, 0 < κ D) (Fm : SimpleNonzeroForm N) :
    0 < stAmpOf κ Fm :=
  mul_pos (lt_min (hκ _) (by norm_num)) (lt_min one_pos (by linarith [Fm.radius_positive]))

theorem stAmpOf_le (κ : StableRoomData → ℝ) (Fm : SimpleNonzeroForm N) :
    stAmpOf κ Fm ≤ min 1 (Fm.radius / 2) / 64 := by
  unfold stAmpOf
  have h : 0 ≤ min 1 (Fm.radius / 2) := le_min zero_le_one (by linarith [Fm.radius_positive])
  calc min (κ (nzStRoomData Fm)) (1 / 64) * min 1 (Fm.radius / 2)
      ≤ 1 / 64 * min 1 (Fm.radius / 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) h
    _ = _ := by ring

/-- The room of an explicit stable spec below the library of a normalization. -/
def stRoomOf {S : StableSpec} {Nn : StableFormalNormalization S} (B : StableLibrarySize Nn)
    (amp : ℝ) (hamp : 0 < amp) (hle : amp ≤ S.stateRadius / 4) : StRoom S where
  thr := max (stableThreshold S) B.threshold
  amp := amp
  slack := min (S.parameterRadius / 2) B.parameterRadius
  thr_ge := le_max_left _ _
  amp_pos := hamp
  amp_le := hle
  slack_pos := lt_min (by linarith [S.parameterRadius_positive]) B.parameter_positive
  slack_le := min_le_left _ _

/-- The parameter point of a tuple `(ω, χ, δ, M)`. -/
def stPar (z : Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ) :
    Space (StDim N) :=
  slowActionParameter z.1 z.2.1 z.2.2.1 z.2.2.2

theorem stPar_continuous :
    Continuous (stPar (N := N)) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [stPar, slowActionParameter, Fin.append_left]
      exact (continuous_apply l).comp continuous_fst
    · simp only [stPar, slowActionParameter, Fin.append_left, Fin.append_right]
      exact (continuous_apply l).comp (continuous_fst.comp continuous_snd)
  · simp only [stPar, slowActionParameter, Fin.append_right]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop

/-- The compact zone of parameter tuples of a branch. -/
def stZone (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :
    Set (Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ) :=
  closure (physOrdA Fm) ×ˢ (closedBall 0 (Fm.radius / (4 * Real.exp (addExpSum (nonzeroSlow N hlam))))
    ×ˢ (Icc (-(1 / 32)) (1 / 32) ×ˢ Icc 0 3))

theorem stZone_compact (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :
    IsCompact (stZone Fm hlam) :=
  (physOrdA_closure_compact Fm).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod isCompact_Icc))

/-- The center of a tuple of the zone. -/
def centerOf (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (z : Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ)
    (hz : z ∈ stZone Fm hlam) : StCenter Fm hlam where
  ω0 := z.1
  χ0 := z.2.1
  δ0 := z.2.2.1
  M0 := z.2.2.2
  hω0 := by
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hz.1 (Fm.radius / 2)
      (by linarith [Fm.radius_positive])
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [← dist_eq_norm]; exact hdist⟩
  hχ0 := by
    have h := mem_closedBall_zero_iff.mp hz.2.1
    have hE := Real.exp_pos (addExpSum (nonzeroSlow N hlam))
    calc ‖z.2.1‖ * Real.exp (addExpSum (nonzeroSlow N hlam))
        ≤ Fm.radius / (4 * Real.exp (addExpSum (nonzeroSlow N hlam))) *
          Real.exp (addExpSum (nonzeroSlow N hlam)) := mul_le_mul_of_nonneg_right h hE.le
      _ = Fm.radius / 4 := by field_simp
  hδ0 := abs_le.mpr hz.2.2.1
  hM0 := hz.2.2.2

theorem centerOf_pt (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (z : Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ)
    (hz : z ∈ stZone Fm hlam) : (centerOf Fm hlam z hz).pt = stPar z := rfl

/-- A finite family of explicit stable rooms with libraries covering the zone,
for one orientation. -/
structure StFamily (κ : StableRoomData → ℝ) (Fm : SimpleNonzeroForm N)
    (hlam : N.clockPower ≠ 0) (rev : Bool) where
  count : ℕ
  C : Fin count → StCenter Fm hlam
  M : ∀ q, StRoom (nzStableSpec Fm hlam rev (C q))
  lib : ∀ q, RetestablePrimitiveLibrary (.stable (nzStableSpec Fm hlam rev (C q)) (M q).certificate)
  amp_eq : ∀ q, (M q).amp = stAmpOf κ Fm
  cover : ∀ z ∈ stZone Fm hlam, ∃ q, ‖stPar z - (C q).pt‖ < (M q).slack

theorem exists_stFamily (κ : StableRoomData → ℝ) (hκ : ∀ D, 0 < κ D)
    (hlib : StableExplicitLibrary κ) (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (rev : Bool) : Nonempty (StFamily κ Fm hlam rev) := by
  classical
  have hamp := stAmpOf_pos κ hκ Fm
  have hle : stAmpOf κ Fm ≤ Fm.radius / 2 / 4 := by
    have h1 := stAmpOf_le κ Fm
    have h2 : min 1 (Fm.radius / 2) ≤ Fm.radius / 2 := min_le_right _ _
    linarith
  choose Nn B hB hBlib using fun z (hz : z ∈ stZone Fm hlam) =>
    hlib (nzStableSpec Fm hlam rev (centerOf Fm hlam z hz))
  set M : ∀ z (hz : z ∈ stZone Fm hlam), StRoom (nzStableSpec Fm hlam rev (centerOf Fm hlam z hz)) :=
    fun z hz => stRoomOf (B z hz) (stAmpOf κ Fm) hamp hle with hMdef
  have hcompat : ∀ z (hz : z ∈ stZone Fm hlam), (B z hz).Compatible (M z hz).certificate := by
    intro z hz
    refine ⟨le_max_right _ _, ?_, min_le_right _ _⟩
    show stAmpOf κ Fm ≤ (B z hz).inputRadius
    refine le_trans ?_ (hB z hz)
    show stAmpOf κ Fm ≤ κ (nzStRoomData Fm) * (Fm.radius / 2)
    unfold stAmpOf
    have h0 : 0 ≤ min 1 (Fm.radius / 2) := le_min zero_le_one (by linarith [Fm.radius_positive])
    calc min (κ (nzStRoomData Fm)) (1 / 64) * min 1 (Fm.radius / 2)
        ≤ κ (nzStRoomData Fm) * min 1 (Fm.radius / 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) h0
      _ ≤ κ (nzStRoomData Fm) * (Fm.radius / 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hκ _).le
  set U : ∀ z ∈ stZone Fm hlam, Set (Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ) :=
    fun z hz => stPar ⁻¹' ball (stPar z) (M z hz).slack with hU
  have hUn : ∀ z (hz : z ∈ stZone Fm hlam), U z hz ∈ 𝓝 z := fun z hz =>
    stPar_continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (M z hz).slack_pos)
  obtain ⟨t, ht⟩ := (stZone_compact Fm hlam).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    C := fun q => centerOf Fm hlam _ (e.symm q).1.2
    M := fun q => M _ (e.symm q).1.2
    lib := fun q => (Classical.choice (hBlib _ (e.symm q).1.2 _ _ _ (hcompat _ _))).toLibrary
    amp_eq := fun q => rfl
    cover := fun z hz => ?_ }⟩
  obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.mp (ht hz)
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  generalize hy : e.symm (e ⟨y, hyt⟩) = w
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  simpa [hU, mem_ball, dist_eq_norm, centerOf_pt] using hcy

end Hilbert16.BoxKernels
