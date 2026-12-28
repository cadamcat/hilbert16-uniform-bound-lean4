import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# The size of the last-coordinate multiplier

The actual zeroth free-path jet bounds the multiplier in every old band.
On a compact real interval one constant serves both signs and all original
sources of a fixed member. No common compact bound over members is asserted.
Source: 03-separation.tex:1065–1116,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The logarithmic size of an exponential of a real multiple. -/
theorem exponential_logPlusNorm (a : ℝ) (Z : ℂ) :
    logPlusNorm (Complex.exp ((a : ℂ) * Z)) ≤ |a| * |Z.re| := by
  unfold logPlusNorm
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
  change Real.log (max 1 (Real.exp (a * Z.re))) ≤ _
  by_cases harg : 0 ≤ a * Z.re
  · have hge : 1 ≤ Real.exp (a * Z.re) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr harg
    rw [max_eq_right hge, Real.log_exp]
    calc
      a * Z.re ≤ |a * Z.re| := le_abs_self _
      _ = |a| * |Z.re| := abs_mul _ _
  · have hlt : Real.exp (a * Z.re) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (lt_of_not_ge harg)
    rw [max_eq_left hlt.le, Real.log_one]
    positivity

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The zeroth free-path jet bounds the same last scale in any old band. -/
theorem free_scale_norm_bound (geometry : AngularGeometry P) {p : Fin m}
    {lf : Fin k} (hlf : F.freeNode lf = p) (sign : Bool) (j : Fin m)
    (hjp : j ≤ p) {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    ‖Complex.exp (P.freeLog z lf)‖ ≤
      Real.exp (geometry.constant * P.referenceLog p z.re) := by
  have hfree := geometry.free_path_jets sign j lf 0 z (by simpa [hlf] using hjp)
    (Nat.zero_le _) hz
  have hdecomp : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  simpa only [realJet, Function.iterate_zero, id, hdecomp, hlf] using hfree

/-- The actual normalizer has the original band's free-jet bound. -/
theorem normalizer_log_bound (geometry : AngularGeometry P) {p : Fin m}
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ) (sign : Bool) (j : Fin m)
    (hjp : j ≤ p) {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    logPlusNorm (terminalNormalizer P lf a z) ≤
      |a| * Real.exp (geometry.constant * P.referenceLog p z.re) := by
  calc
    logPlusNorm (terminalNormalizer P lf a z) ≤
        |a| * |(Complex.exp (P.freeLog z lf)).re| :=
      exponential_logPlusNorm a _
    _ ≤ |a| * ‖Complex.exp (P.freeLog z lf)‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg a)
    _ ≤ |a| * Real.exp (geometry.constant * P.referenceLog p z.re) :=
      mul_le_mul_of_nonneg_left (free_scale_norm_bound geometry hlf sign j hjp hz)
        (abs_nonneg a)

/-- A single compact-interval bound serves all old bands and both signs. -/
theorem exists_compact_normalizer_bound (geometry : AngularGeometry P) {p : Fin m}
    {lf : Fin k} (hlf : F.freeNode lf = p) (a L R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ sign j, j ≤ p → ∀ z,
      z ∈ (geometry.room sign j).domain → z.re ∈ Set.Icc L R →
        logPlusNorm (terminalNormalizer P lf a z) ≤ K := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc L R) (f := P.referenceLog p)
    (P.referenceLog_smooth p).continuous.continuousOn
  refine ⟨|a| * Real.exp (geometry.constant * B), by positivity, ?_⟩
  intro sign j hjp z hz hinterval
  have href : P.referenceLog p z.re ≤ B :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB z.re hinterval)
  exact (normalizer_log_bound geometry hlf a sign j hjp hz).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left href geometry.constant_positive.le)) (abs_nonneg a))

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- On a fixed member the compact-left constant precedes all source choices. -/
theorem exists_compact_source_normalizer_bound (G : CoupledFamily A E p ell)
    (i : ι) (a L U : ℝ) (last : p.val + 1 = m) :
    ∃ lf : Fin k, F.freeNode lf = p ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ sign q z, ((G.packet i sign).source q).value z ≠ 0 → z.re ∈ Set.Icc L U →
        logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤ K := by
  obtain ⟨lf, hlf⟩ := terminalLevel_free F p last
  obtain ⟨K, hK, hbound⟩ := exists_compact_normalizer_bound (A.test i).geometry hlf a L U
  refine ⟨lf, hlf, K, hK, ?_⟩
  intro sign q z hnz hinterval
  exact hbound sign ((G.packet i sign).sourceBand q) ((G.packet i sign).sourceBand_le q)
    z ((G.packet i sign).source_in_band q hnz) hinterval

end Hilbert16.PackageProofs.TerminalIsolation
