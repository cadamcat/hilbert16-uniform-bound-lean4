import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchDynamics
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.BbarPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FiniteNet
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OnBranch
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OrdStateBounded
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OriginRoot
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.PhysSize
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RateLower
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ReadingsAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ReadingsRegular
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RealizedGap
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.SuppCompact
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.SuppPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TubeOpen
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Root branches of a zero-exponent simple-root box

The realized ordinary blocks and states of a box are bounded, so finitely many
realized centres are close to every realized point. At a centre the realized
root persists to an exact root at zero profiles with half the margin, and the
uniform linearization there gives the linearized clock form of the root
branch through the centre: its support is the set of physical points whose
ordinary block is near the centre and whose state follows the selected root.
A realized point near a centre follows the selected root, because its own
root is a root within the uniqueness disc.
Source: 10-terminal.tex:196–245; 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The linearized clock form of the root branch through a centre. Its
support contains every realized point whose ordinary block is within `ρ₁/2`
and whose state is within `ρ₂` of the centre's.
Source: 10-terminal.tex:196–245. -/
theorem branch_form_of_linearization (F : TerminalAnalyticFrame) (N : TerminalBoxForm P ε)
    (hsimple : SimpleRootHyp F N) (hlam : N.clockPower = 0) (hεR : ε ≤ N.factor.radius)
    {ρ₁ ρ₂ M₁ C₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hC₁ : 1 ≤ C₁)
    {x₀ : Space (a + 2)} (hx₀ : x₀ ∈ P.region) {ζ₀ : ℝ}
    (hζ₀ : |ζ₀ - (P.coordinate x₀).2| < ρ₂)
    (L : ZeroLinearization N.factor.field.value N.profiles.clockPower
      (complexify (N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)))) ζ₀ ρ₁ ρ₂ M₁ C₁)
    (hε : 0 < ε) (hερ₂ : 4 * C₁ * ε < ρ₂) (hερ₁ : 2 * ε < ρ₁)
    {sz : ℝ} (hsz : 0 < sz) (hszε : C₁ * ε ≤ sz) (hroom : 64 * sz ≤ min (ρ₁ / 8) ρ₂)
    (hforce : ∀ j, 64 * sz * M₁ * (N.profiles.count + 1) ≤
      min (ρ₁ / 8) ρ₂ * min (ρ₁ / 8) ρ₂ * |(N.profiles.clockPower j : ℝ)|) :
    ∃ Fm : SimpleZeroForm N, Fm.radius = min (ρ₁ / 8) ρ₂ ∧ Fm.rem.bound = M₁ ∧ Fm.size = sz ∧
      ∀ x ∈ P.region,
        ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) -
          N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i))‖ < ρ₁ / 2 →
        |(P.coordinate x).2 - (P.coordinate x₀).2| < ρ₂ → x ∈ Fm.supp := by
  set ω₀ := N.factor.ordinary (fun i => x₀ (Fin.castAdd 2 i)) with hω₀
  have hR : 0 < min (ρ₁ / 8) ρ₂ := lt_min (by linarith) hρ₂
  have h78 : 7 * ρ₁ / 8 ≤ ρ₁ := by linarith
  have h34 : 3 * ρ₁ / 4 ≤ ρ₁ := by linarith
  obtain ⟨hanB, hanP, hanL⟩ := L.readings_analytic hC₁ hρ₁
  obtain ⟨hne, hreg⟩ := L.readings_regular hC₁ hρ₁
  obtain ⟨hsP, hsL⟩ := L.brPhys_size F hsimple hlam hερ₂ hερ₁ hC₁
  have hεsz : C₁ * ε ≤ sz := hszε
  refine ⟨{
    supp := L.brSupp
    supp_sub := fun x hx => hx.1
    dom := L.tube (7 * ρ₁ / 8)
    dom_open := L.tube_open hC₁ h78
    bbar := L.rBbar
    pot := L.rPot
    lin := L.rLin
    bbar_prof := fun w w' ho hp => by
      unfold ZeroLinearization.rBbar
      rw [L.bbar_read (complexify w) (complexify w')
        (by rw [argOrdC_complexify (N := N), argOrdC_complexify (N := N), ho])
        (by rw [argProfC_complexify (N := N), argProfC_complexify (N := N), hp])]
    pot_ord_prof := fun w w' ho hp => by
      unfold ZeroLinearization.rPot
      rw [L.pot_read (complexify w) (complexify w')
        (by rw [argOrdC_complexify (N := N), argOrdC_complexify (N := N), ho])
        (by rw [argProfC_complexify (N := N), argProfC_complexify (N := N), hp])]
    bbar_analytic := hanB
    pot_analytic := hanP
    lin_analytic := hanL
    bbar_ne := hne
    lin_regular := hreg
    phys_dom := L.brSupp_compact F hsimple hεR hερ₂ hερ₁ hC₁ hρ₁
    suppDom := L.tube (3 * ρ₁ / 4)
    suppDom_open := L.tube_open hC₁ h34
    supp_arg := fun x hx => hx.2
    supp_dom := fun x hx h => ⟨hx, h⟩
    rem := L.rem
    radius := min (ρ₁ / 8) ρ₂
    radius_positive := hR
    rem_room := fun x hx w hω hX hz => by
      apply L.rem_room
      have hx2 := hx.2.1
      rw [boxArg_ord] at hx2
      have hωx : ‖complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) -
          complexify ω₀‖ < 3 * ρ₁ / 4 := by
        have : complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) - complexify ω₀ =
            complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω₀) := by
          funext l; simp [complexify]
        rw [this, Hilbert16.TerminalAnnuli.norm_complexify]; exact hx2
      have hR8 : min (ρ₁ / 8) ρ₂ ≤ ρ₁ / 8 := min_le_left _ _
      have hR2 : min (ρ₁ / 8) ρ₂ ≤ ρ₂ := min_le_right _ _
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · calc ‖argOrdC w - complexify ω₀‖
            ≤ ‖argOrdC w - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ +
              ‖complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) - complexify ω₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ρ₁ / 8 + 3 * ρ₁ / 4 := add_lt_add (hω.trans_le hR8) hωx
          _ < ρ₁ := by linarith
      · exact hX.trans_le (hR8.trans (by linarith))
      · rw [sub_zero]; exact hz.trans_le (hR8.trans (by linarith))
      · exact hX.trans_le hR2
      · exact hz.trans_le hR2
    rem_zero := L.rem_zero
    size := sz
    size_positive := hsz
    size_room := hroom
    size_forcing := fun j => by rw [L.rem_bound]; exact hforce j
    phys_prof := fun x hx j => (hsP x hx j).trans hεsz
    phys_lin := fun x hx => (hsL x hx).trans hεsz
    supp_path := L.brSupp_path F hsimple hεR hερ₂ hερ₁ hC₁
    bbar_path := L.brBbar_path hρ₁ hC₁
    dynamics := L.brDynamics F hsimple hlam hεR hερ₂ hερ₁ hC₁ hρ₁ }, rfl, L.rem_bound, rfl, ?_⟩
  intro x hx hωx hzx
  have hω : ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω₀‖ < ρ₁ := by linarith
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
