import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCenterPackages.Pending.CommonRefinement
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # The common independent input product of a finite calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonProduct

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCenterPackages Hilbert16.EliminationCharts

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (Y : Fin s → PacketCore T F n b)

def ordinary := C.ordinaryDomain ∩ ⋂ i, (Y i).ordinaryDomain
def free := C.freeDomain ∩ ⋂ i, (Y i).freeDomain

theorem mem (x : Space (n+k)) :
    x ∈ productSet (ordinary C Y) (free C Y) ↔
      x ∈ C.realDomain ∧ ∀ i, x ∈ (Y i).realDomain := by
  constructor
  · intro h
    exact ⟨(C.real_domain_product x).mpr ⟨h.1.1,h.2.1⟩,
      fun i => ((Y i).real_domain_product x).mpr
        ⟨mem_iInter.mp h.1.2 i,mem_iInter.mp h.2.2 i⟩⟩
  · rintro ⟨hx,h⟩
    have old := (C.real_domain_product x).mp hx
    have each i := ((Y i).real_domain_product x).mp (h i)
    exact ⟨⟨old.1,mem_iInter.mpr fun i => (each i).1⟩,
      ⟨old.2,mem_iInter.mpr fun i => (each i).2⟩⟩

theorem base : Inside C (ordinary C Y) (free C Y) :=
  ⟨C.ordinaryDomain_open.inter (isOpen_iInter_of_finite fun i => (Y i).ordinaryDomain_open),
    ⟨C.ordinary_contains,mem_iInter.mpr fun i => (Y i).ordinary_contains⟩,
    C.freeDomain_open.inter (isOpen_iInter_of_finite fun i => (Y i).freeDomain_open),
    fun x hx => ((mem C Y x).mp hx).1⟩

theorem operand (i : Fin s) : Inside (Y i) (ordinary C Y) (free C Y) :=
  ⟨(base C Y).1,(base C Y).2.1,(base C Y).2.2.1,fun x hx => ((mem C Y x).mp hx).2 i⟩

variable (agrees : Compatible C Y)

include agrees in
/-- The refinement is fixed before a target is specified. Only
an eventual tail must enter the product, and the same working
request serves all the operands.
Source: `04-calculus.tex:34–77,223–241,288–313,623–652`. -/
theorem cofinal (R : PacketRequest m n k b) :
    ∃ Q : PacketRequest m n k b, R.Refines Q ∧ ∀ A : PacketTargets C Q,
      ∀ᶠ j in atTop, A.point j ∈ productSet (ordinary C Y) (free C Y) := by
  let claim (i : Fin s) (Q : PacketRequest m n k b) :=
    ∀ A : PacketTargets C Q, ∀ᶠ j in atTop, A.point j ∈ (Y i).realDomain
  have monotone i (U V : PacketRequest m n k b) (le : U.Refines V) (pay : claim i U) : claim i V :=
    fun A => pay (A.weaken le)
  obtain ⟨Q,le,each⟩ := request_common_refinement claim monotone
    (fun i S => (agrees i).cofinal S) R
  refine ⟨Q,le,fun A => ?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i => each i A)] with j hj
  exact (mem C Y _).mpr ⟨A.point_admissible j,hj⟩

include agrees in
theorem restriction : PacketRestriction C (recut C (ordinary C Y) (free C Y) (base C Y)) :=
  ⟨rfl,rfl,rfl,rfl,(base C Y).2.2.2,cofinal C Y agrees⟩

include agrees in
theorem operand_restriction (i : Fin s) :
    PacketRestriction (Y i) (recut (Y i) (ordinary C Y) (free C Y) (operand C Y i)) := by
  refine ⟨rfl,rfl,rfl,rfl,(operand C Y i).2.2.2,fun R => ?_⟩
  obtain ⟨Q,le,all⟩ := cofinal C Y agrees R
  exact ⟨Q,le,fun A => all (PacketTargets.ofRestriction (agrees i) Q.refines_refl A)⟩

include agrees in
theorem tail (A : PacketRegimeWitness C) :
    ∀ᶠ j in atTop, A.point j ∈ productSet (ordinary C Y) (free C Y) :=
  packetRestriction_eventually_mem_regime (restriction C Y agrees) A
    (PacketRequest.nonempty m n k b).some

#print axioms restriction
#print axioms operand_restriction
#print axioms tail

end Hilbert16.CleanRoom.CommonProduct
