import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The independent jets of atoms at a retained target -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {t : PacketTest F n b R}
  (E : PacketEvaluation C t) {z : ℂ} {W : Set (ComplexSpace (n+k))}
  (op : IsOpen W) (mem : t.input z ∈ W)

include op mem in
theorem atom_jet (a : PacketAtom C) (inside : z ∈ a.domain E)
    (v : ComplexSpace (n+k) → ℂ)
    (rep : ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
        EqOn v (a.function.value r) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) v W ∧
      ∀ w, complexIndependentJet w v (t.input z) = (a.evaluation E).jet w z := by
  obtain ⟨r,tag,sub,eq⟩ := rep
  have same : v =ᶠ[𝓝 (t.input z)] a.function.value r := by
    filter_upwards [op.mem_nhds mem] with x hx using eq hx
  refine ⟨((a.function.smooth r).mono sub).congr eq,?_⟩
  intro w
  exact ((complexIndependentJet_eventuallyEq same w).self_of_nhds).trans
    (evaluation_jet_at_representative (a.evaluation E) inside ⟨r,sub mem,tag⟩ w).symm

include op mem in
/-- The transition weight computed with a representative of
the formula's own logarithm. Only membership in the room at
this point is needed. Source: `04-calculus.tex:95–109,141–173`. -/
theorem atom_weight (sign : Bool) (j : Fin m) (a : ℝ)
    (hz : z ∈ (t.geometry.room sign j).domain)
    (v : ComplexSpace (n+k) → ℂ)
    (rep : ∃ r : (C.logarithm sign j j).Representative,
      (C.logarithm sign j j).tag r = (E.logarithm sign j j).lift ∧
        W ⊆ (C.logarithm sign j j).domain r ∧ EqOn v ((C.logarithm sign j j).value r) W) :
    let weight := fun x => Complex.exp (-(a : ℂ) * Complex.exp (v x))
    ContDiffOn ℝ (⊤ : ℕ∞) weight W ∧
    ∀ w, complexIndependentJet w weight (t.input z) = transitionWeightJet E sign j a w z := by
  intro weight
  obtain ⟨r,tag,sub,eq⟩ := rep
  have smooth := (((C.logarithm sign j j).smooth r).mono sub).congr eq
  refine ⟨(contDiffOn_const.mul smooth.cexp).cexp,?_⟩
  obtain ⟨room,atPoint,lift,_,_⟩ := exists_band_room E sign j hz
  have marks : (C.logarithm sign j j).tag r =
      (C.logarithm sign j j).tag (room.logarithm j) :=
    tag.trans ((E.logarithm_lift sign j j).trans (lift.symm.trans (room.logarithm_lift j).symm))
  have agree : weight =ᶠ[𝓝 (t.input z)]
      (fun x => Complex.exp (-(a : ℂ) * room.scaleValue j x)) := by
    filter_upwards [op.mem_nhds mem,room.domain_open.mem_nhds atPoint] with x hx h
    have same := (eq hx).trans ((C.logarithm sign j j).overlap r (room.logarithm j) marks
      ⟨sub hx,(room.mem_domain x).mp h |>.1 j⟩)
    dsimp only [weight]
    rw [same]
    rfl
  intro w
  exact ((complexIndependentJet_eventuallyEq agree w).self_of_nhds).trans
    (transitionWeightJet_eq_complexIndependentJet E sign j a w hz room atPoint lift)

#print axioms atom_jet
#print axioms atom_weight

end Hilbert16.CleanRoom.Calculation
