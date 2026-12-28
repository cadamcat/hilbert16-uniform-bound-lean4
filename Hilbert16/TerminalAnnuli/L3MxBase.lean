import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3MixAdmit
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Short increasing subarcs of a cell lie in the short mixed base

The mixed room of the small-slope spec admits the passage arguments of an
increasing piece of an actual path: the left amplitudes are straightened
profiles at the left end, the drifted right amplitudes exceed the right-end
profiles by at most the displacement exponential, and the ordinary parameter
is near the spec center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The displacement cap of a cell. -/
def L3CellData.Zb {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (slope am : ℝ) : ℝ :=
  slope * Z.T.fastK * (2 * (N.profiles.count * Z.y0)) * (2 / (am / 2))

/-- The drifted right amplitude is bounded by the displacement exponential. -/
theorem drift_amp_le (χj aj βj θ2 v1 v2 q y0 Zb βm : ℝ)
    (hy : |χj * Real.exp (aj * θ2 + βj * v2)| ≤ y0)
    (hz : |v2 - v1 - q| ≤ Zb) (hβ : |βj| ≤ βm) (hβm : 0 ≤ βm) :
    |χj * Real.exp (aj * θ2 + βj * v1 + βj * q)| ≤ y0 * Real.exp (βm * Zb) := by
  have e : χj * Real.exp (aj * θ2 + βj * v1 + βj * q) =
      χj * Real.exp (aj * θ2 + βj * v2) * Real.exp (βj * (v1 + q - v2)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hZ : 0 ≤ Zb := le_trans (abs_nonneg _) hz
  apply mul_le_mul hy _ (Real.exp_pos _).le (le_trans (abs_nonneg _) hy)
  apply Real.exp_le_exp.mpr
  calc βj * (v1 + q - v2) ≤ |βj * (v1 + q - v2)| := le_abs_self _
    _ = |βj| * |v2 - v1 - q| := by rw [abs_mul, abs_sub_comm]; ring_nf
    _ ≤ βm * Zb := mul_le_mul hβ hz (abs_nonneg _) hβm

/-- Short increasing subarcs lie in the short mixed base. -/
theorem l3_mx_base {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀) {κ : ℚ}
    (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ) (hRβ : R.βmax = Z.T.βmax)
    (hry : (N.profiles.count : ℝ) * Z.y0 < Z.T.rF) (hy0r : Z.y0 < Z.T.rF)
    (hsmallK : R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4)
    (o0r : Space N.factor.ordinaryCount) (ho0r : ‖complexify o0r - Z.T.o0‖ ≤ Z.T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ Z.T.δ / 4)
    (hρX : ρX * Real.exp (Z.T.βmax * Rz) ≤ min Z.T.r0 Z.T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M1 : MixedRoom (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).spec)
    (hamp : Z.y0 * Real.exp (R.βmax * Z.Zb R.slope R.am) < M1.amp)
    (hmax : R.slope < M1.maxSlope) (hpc : |pc| + R.slope < M1.pSlack)
    (Lmax : ℝ) (i j : Fin C.count) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hordc : ‖N.factor.ordinary (A.parameter V) - o0r‖ < M1.pSlack)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β)
    (hshort : (C.sign : ℝ) * logClockAlong P V γ β - (C.sign : ℝ) * logClockAlong P V γ α < Lmax)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4))
    (hdomL : Fin.append (C.param V) (planeCoordinates (γ α)) ∈ C.domain i)
    (hdomR : Fin.append (C.param V) (planeCoordinates (γ β)) ∈ C.domain j)
    (hsgn : 0 < (κ : ℝ) * signedAmpD C N (A.parameter V))
    (hslope : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ R.slope) :
    Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
      gMxBase Z.G i j Z.T Z.L (l3aq C N)
        (l3SpecData Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax)
        M1 Lmax := by
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  obtain ⟨hub, W, s, hspos, hsle, hΘL, hΥL, hΘR, hΥR, hphat, hy, _, hdisp⟩ :=
    l3_path_full Z hm hc hε hs hε0 R hRβ hry hy0r hsmallK i j V hV γ hαβ hγ hreg hinc hord hord4
      hdomL hdomR hsgn hslope
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  set Wt := fun θ => Z.T.straightState ord χ (W θ) with hWt
  set y := Fin.append (Z.par V) (endpointPair (γ α) (γ β)) with hydef
  have hord' : gord y = ord := gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hchi : gchi y = χ := gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hβm : 0 ≤ R.βmax := by rw [hRβ]; exact Z.T.βmax_nonneg
  have hy0nn : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hK := Z.T.fastK_nonneg
  have hZb0 : 0 ≤ Z.Zb R.slope R.am := by
    unfold L3CellData.Zb
    have := R.am_pos
    have := R.slope_nonneg
    positivity
  have hexp1 : Z.y0 ≤ Z.y0 * Real.exp (R.βmax * Z.Zb R.slope R.am) := by
    have : 1 ≤ Real.exp (R.βmax * Z.Zb R.slope R.am) :=
      Real.one_le_exp (mul_nonneg hβm hZb0)
    nlinarith
  have hzb : |Wt θβ - Wt θα - (κ : ℝ) * s * (θβ - θα)| ≤ Z.Zb R.slope R.am := by
    have h := hdisp θβ (right_mem_Icc.mpr hinc.le)
    refine h.trans ?_
    unfold L3CellData.Zb
    have hm : 0 ≤ 2 / (R.am / 2) := by have := R.am_pos; positivity
    have h2 : 0 ≤ 2 * (N.profiles.count * Z.y0) := by positivity
    apply mul_le_mul_of_nonneg_right _ hm
    apply mul_le_mul_of_nonneg_right _ h2
    exact mul_le_mul_of_nonneg_right hsle hK
  refine ⟨hub, ?_, ?_⟩
  · show gMxBranch Z.G i j Z.T Z.L (l3aq C N) _ y ∈ M1.domain
    unfold gMxBranch
    rw [hord', hchi, hphat, hΘL, hΥL, hΘR]
    refine l3_args_admit Z.T R Z.hβ o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax M1
      ord χ θα (Wt θα) θβ hinc s hspos hsle (lt_of_le_of_lt hsle hmax) ?_ ?_ ?_
    · intro i'
      have := hy θα (left_mem_Icc.mpr hinc.le)
        (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inl i'))
      simp only [logTrajProfiles] at this
      linarith
    · intro i'
      have h1 := hy θβ (right_mem_Icc.mpr hinc.le)
        (partitionEquiv (l3LeftSet Z.S0 (l3aq C N) N.profiles.statePower κ) (.inr i'))
      simp only [logTrajProfiles] at h1
      have h2 := drift_amp_le _ _ _ θβ (Wt θα) (Wt θβ) ((κ : ℝ) * s * (θβ - θα)) Z.y0
        (Z.Zb R.slope R.am) R.βmax h1 hzb (R.β_le _) hβm
      linarith
    · have hpS : 0 < M1.pSlack := lt_of_le_of_lt (norm_nonneg _) hordc
      rw [pi_norm_lt_iff hpS]
      intro l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp only [Pi.sub_apply, Fin.snoc_last]
        have hκa := R.κ_abs
        calc ‖(κ : ℝ) * s - pc‖ ≤ |(κ : ℝ) * s| + |pc| := by
              rw [Real.norm_eq_abs]; exact abs_sub _ _
          _ = s + |pc| := by rw [abs_mul, hκa, one_mul, abs_of_pos hspos]
          _ < M1.pSlack := by linarith
      · simp only [Pi.sub_apply, Fin.snoc_castSucc]
        have := norm_le_pi_norm (ord - o0r) l'
        simp only [Pi.sub_apply] at this
        linarith
  · show gLen i j y < Lmax
    unfold gLen
    rw [hΘL, hΘR]; exact hshort

#print axioms l3_mx_base

end Hilbert16.TerminalAnnuli
