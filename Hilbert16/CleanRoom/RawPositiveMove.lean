import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Positive operands under an ordinary change of raw coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  (M : Move b c) {Y : Fin (d + 1) → RealPacketField Tag F n b}

/-- Every elementary ordinary substitution takes the new base to
the old one and pulls germs back at these points. -/
theorem tendsto_base : Tendsto M.ordinary (𝓝 c) (𝓝 b) := by
  cases M with
  | affine b c L =>
    simpa only [ordinary,affineOrdinaryMap_base] using
      (affineOrdinaryMap_analytic b c L c).continuousAt.tendsto
  | @passive n q b r _ _ =>
    simpa only [ordinary,passiveOrdinaryProjection_point] using
      (passiveOrdinaryProjection (𝕜 := ℝ) n q).continuous.tendsto (Fin.append b r)
  | «section» _ =>
    apply tendsto_pi_nhds.mpr
    intro i
    induction i using Fin.lastCases with
    | last => simp only [ordinary,Fin.snoc_last,Pi.zero_apply]; exact tendsto_const_nhds
    | cast j =>
      simp only [ordinary,Fin.snoc_castSucc,Pi.zero_apply]
      exact (continuous_apply j).tendsto (0 : Space _)

/-- A zero coefficient stays zero under the actual ordinary
map. No positivity is needed on the other slots.
Source: `04-calculus.tex:197–205,1107–1137`. -/
theorem positive_of_pull (h : M.RawPull Y) (j : Fin (d+1)) (pos : (Y j).Positive) :
    (h.choose j).tree.array.IsPositive := by
  have eq := (h.pulls M Y j).2.2.2.2.2.2.2.2.2.1
  intro sign ν neg
  let f : Germ (𝓝 b) ℂ := ((Y j).core.tree.array sign).coeff ν
  have zero : f = 0 := congrArg Subtype.val (pos sign ν neg)
  have out : ((Quotient.out f : Space n → ℂ) : Germ (𝓝 b) ℂ) = f := Quotient.out_eq f
  have vanishes : Quotient.out f =ᶠ[𝓝 b] fun _ => (0 : ℂ) := Germ.coe_eq.mp (out.trans zero)
  apply Subtype.ext
  exact (eq sign ν).trans (Germ.coe_eq.mpr (M.tendsto_base.eventually vanishes))

/-- If all operands are positive, the same raw calculation
also gives the ordinary change for the chart history.
Source: `04-calculus.tex:223–241,1068–1105,1121–1133`. -/
theorem calculate_of_pull (h : M.RawPull Y) (pos : ∀ i, (Y i).Positive) :
    (M.calculate Y).isSome := by
  have common : Stage.Common h.choose := by
    refine ⟨h.choose_spec.1,h.choose_spec.2.1,fun j => M.positive_of_pull h j (pos j),
      h.listed M Y,?_⟩
    intro j x hx
    rw [((h.pulls M Y j).2.2.1 x hx).1,Complex.ofReal_im]
  have ok : Nonempty (Stage.Pullback Y c M.ordinary (M.input k) (M.complexInput k)) :=
    ⟨h.choose,common,h.pulls M Y⟩
  unfold calculate Stage.pull
  rw [dite_eq_left ok]
  rfl

#print axioms tendsto_base
#print axioms positive_of_pull
#print axioms calculate_of_pull

end Hilbert16.CleanRoom.Move
