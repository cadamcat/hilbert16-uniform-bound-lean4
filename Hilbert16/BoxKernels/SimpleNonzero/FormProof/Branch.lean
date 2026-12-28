import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Dynamics
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.GammaConst
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.LinSize
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.NzPhysSize
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.NzReadings
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Readings
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Branch
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OnBranch
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ReadingsAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ReadingsRegular
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.SuppCompact
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.SuppPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TubeOpen
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Root branches of a simple-root box with nonzero time exponent

The root branch through a centre is the one of the linearized clock form:
its support, reading domain, linear state and path invariance are those of
the linearized clock data. The additive action data at the same centre add
the shift, the base value and the resonant part, the additive remainder with
its room, the constancy of `γ` and the additive equation along actual paths.
Source: 10-terminal.tex:196–218, 266–316.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The additive action form of the root branch through a centre. Its
support contains every realized point whose ordinary block is within `ρ₁/2`
and whose state is within `ρ₂` of the centre's.
Source: 10-terminal.tex:266–316. -/
theorem nonzero_branch_form_of_linearization (F : TerminalAnalyticFrame) (N : TerminalBoxForm P ε)
    (hsimple : SimpleRootHyp F N) (hlam : N.clockPower ≠ 0) (hεR : ε ≤ N.factor.radius)
    {ρ₁ ρ₂ ρ₃ M₁ C₁ M₂ C₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    {x₀ : Space (a + 2)} (hx₀ : x₀ ∈ P.region) {ζ₀ : ℝ}
    (hζ₀ : |ζ₀ - (P.coordinate x₀).2| < ρ₂)
    (L : ZeroLinearization N.factor.field.value N.profiles.clockPower
      (complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))) ζ₀ ρ₁ ρ₂ M₁ C₁)
    (Z : NonzeroLinearization N.factor.field.value N.profiles.clockPower N.clockPower
      (complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))) L.root L.lin ρ₁ ρ₃ M₂ C₂)
    (hε : 0 < ε) (hερ₂ : 4 * C₁ * ε < ρ₂) (hερ₁ : 2 * ε < ρ₁) (hε₃ : C₂ * ε < ρ₃)
    {sz : ℝ} (hsz : 0 < sz) (hszε : C₁ * ε ≤ sz) (hszε₂ : C₂ * ε ≤ sz)
    (hroom : 64 * sz ≤ min (ρ₁ / 8) ρ₃) :
    ∃ Fm : SimpleNonzeroForm N, Fm.radius = min (ρ₁ / 8) ρ₃ ∧ Fm.remA.bound = M₂ ∧
      Fm.size = sz ∧ ∀ x ∈ P.region,
        ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) -
          N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))‖ < ρ₁ / 2 →
        |(P.coordinate x).2 - (P.coordinate x₀).2| < ρ₂ → x ∈ Fm.supp := by
  have hR : 0 < min (ρ₁ / 8) ρ₃ := lt_min (by linarith) hρ₃
  have h78 : 7 * ρ₁ / 8 ≤ ρ₁ := by linarith
  have h34 : 3 * ρ₁ / 4 ≤ ρ₁ := by linarith
  obtain ⟨hanS, hanB, hanR, hpos, hne, hrB, hrS, hrR⟩ := Z.nz_readings (L := L) hC₁ hρ₁
  obtain ⟨hsP, hsQ⟩ := Z.nz_phys_size (L := L) F hsimple hερ₂ hερ₁ hC₁ hC₂
  refine ⟨{
    supp := L.brSupp
    supp_sub := fun x hx => hx.1
    dom := L.tube (7 * ρ₁ / 8)
    dom_open := L.tube_open hC₁ h78
    shift := Z.rShift
    base := Z.rBase
    rest := Z.rRest
    lin := L.rLin
    base_ord := fun w w' ho => hrB w w' ho
    shift_ord_prof := hrS
    rest_ord_prof := hrR
    shift_analytic := hanS
    base_analytic := hanB
    rest_analytic := hanR
    lin_analytic := (L.readings_analytic hC₁ hρ₁).2.2
    shift_pos := hpos
    base_ne := hne
    lin_regular := (L.readings_regular hC₁ hρ₁).2
    phys_dom := L.brSupp_compact F hsimple hεR hερ₂ hερ₁ hC₁ hρ₁
    suppDom := L.tube (3 * ρ₁ / 4)
    suppDom_open := L.tube_open hC₁ h34
    supp_arg := fun x hx => hx.2
    supp_dom := fun x hx h => ⟨hx, h⟩
    remA := Z.remA
    radius := min (ρ₁ / 8) ρ₃
    radius_positive := hR
    remA_room := fun x hx w hω hX hz => by
      apply Z.remA_room
      have hx2 := hx.2.1
      rw [boxArg_ord] at hx2
      have hωx : ‖complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) -
          complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖ < 3 * ρ₁ / 4 := by
        have : complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) - complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))) =
            complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))) := by
          funext l; simp [complexify]
        rw [this, Hilbert16.TerminalAnnuli.norm_complexify]; exact hx2
      have hR8 : min (ρ₁ / 8) ρ₃ ≤ ρ₁ / 8 := min_le_left _ _
      have hR3 : min (ρ₁ / 8) ρ₃ ≤ ρ₃ := min_le_right _ _
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · calc ‖argOrdC w - complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖
            ≤ ‖argOrdC w - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ +
              ‖complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) - complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ρ₁ / 8 + 3 * ρ₁ / 4 := add_lt_add (hω.trans_le hR8) hωx
          _ < ρ₁ := by linarith
      · exact hX.trans_le (hR8.trans (by linarith))
      · rw [sub_zero]; exact hz.trans_le (hR8.trans (by linarith))
      · exact hX.trans_le hR3
      · exact hz.trans_le hR3
    remA_zero := Z.remA_zero
    size := sz
    size_positive := hsz
    size_room := hroom
    phys_prof := fun x hx j => (hsP x hx j).trans hszε₂
    phys_ratio := fun x hx => (hsQ x hx).trans hszε₂
    phys_lin := fun x hx => (L.brLin_size F hsimple hεR hερ₂ hερ₁ hC₁ x hx).trans hszε
    supp_path := L.brSupp_path F hsimple hεR hερ₂ hερ₁ hC₁
    gamma_const := Z.nz_gamma_const (L := L) F hsimple hερ₂ hερ₁ hC₁ hρ₁
    dynamics_action := Z.nz_dynamics (L := L) F hsimple hεR hlam hερ₂ hερ₁ hC₁ hρ₁ hε₃ hC₂ },
    rfl, Z.remA_bound, rfl, ?_⟩
  intro x hx hωx hzx
  have hω : ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))‖ < ρ₁ := by linarith
  have hz3 : |(P.coordinate x).2 - ζ₀| < 3 * ρ₂ := by
    have := abs_sub_lt_iff.mp hζ₀
    have := abs_sub_lt_iff.mp hzx
    rw [abs_sub_lt_iff]; constructor <;> linarith
  have hon := L.realized_on_branch F hsimple hεR hερ₂ hερ₁ hC₁ hx hω hz3
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [boxArg_ord]; linarith
  · have h1 := realized_prof_norm (N := N) hx hε
    refine h1.trans_le (le_min (by linarith) ?_)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [boxArg_last]
    have : ε < ρ₂ / 2 := by nlinarith
    linarith

end Hilbert16.BoxKernels
