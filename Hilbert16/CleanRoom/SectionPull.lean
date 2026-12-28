import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # Restriction of every old raw to the ordinary zero section -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryProducers

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
  {Y : Fin (d+1) → RealPacketField Tag F (n+1) 0}
  {B : PacketRegimeWitness (Y 0).core}

/-- The independent map inserts zero after the ordinary block.
All old lifts and both lateral germs use that same substitution.
Source: `04-calculus.tex:95–109,223–241,1089–1105`,
`05-elimination.tex:723–748,878–941`. -/
theorem Move.section_pull (P : RealPacketField Tag F (n+1) 0) :
    Stage.Pull (Move.section n).ordinary ((Move.section n).input k)
      ((Move.section n).complexInput k) P (pullbackCore P.core) := by
  have ord : (Move.section n).ordinary = ordinaryZeroSection n :=
    funext fun x => (ordinaryZeroSection_apply n x).symm
  have real : (Move.section n).input k = sectionInputMap (n := n) (k := k) :=
    funext fun x => (sectionInputMap_apply x).symm
  have cmplx : (Move.section n).complexInput k = complexZeroSection n k :=
    funext fun x => (complexZeroSection_apply n k x).symm
  rw [ord,real,cmplx]
  refine ⟨rfl,fun _ => Iff.rfl,fun x hx => Stage.scalar_scale P _ hx,rfl,
    Stage.localPullback_linear _ _,fun _ _ => Stage.localPullback_linear _ _,
    fun _ _ _ => Stage.localPullback_linear _ _,fun _ => Stage.localPullback_linear _ _,
    fun _ _ _ => Stage.localPullback_linear _ _,?_,?_,rfl,fun _ => HEq.rfl⟩
  · exact Stage.ordinaryGerms_pullback _ ((ordinaryZeroSection n).analyticAt 0)
      (ordinaryZeroSection_zero n) (pullbackCore_coeff P.core)
  · intro i
    exact Stage.ordinaryGerms_pullback _ ((ordinaryZeroSection n).analyticAt 0)
      (ordinaryZeroSection_zero n) (pullbackTree_coeff (P.core.backgroundAtlas i).tree)

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {c : Space l}
  {P : RealPacketField T G l c} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (H : RawStack source Y B)

include H

theorem RawStack.section_domain (i) :
    (pullbackCore (Y i).core).realDomain = (pullbackCore (Y 0).core).realDomain :=
  congrArg (fun D => sectionInputMap (n := n) (k := k) ⁻¹' D) (H.ready.2.2.2 i)

theorem RawStack.section_compatible :
    Compatible (pullbackCore (Y 0).core) (fun i => pullbackCore (Y i).core) := by
  intro i
  have compat := H.ready.2.2.1 i
  refine ⟨?_,?_,?_,?_,(H.section_domain i).subset,
    fun R => ⟨R,R.refines_refl,fun X => Eventually.of_forall fun j => ?_⟩⟩
  · exact congrArg (fun g => fun j => pullbackAtlas (g j)) compat.backgroundAtlas
  · exact congrArg (fun g => fun s j l => (g s j l).linearPullback (complexZeroSection n k))
      compat.background
  · exact congrArg (fun g => fun s j l => (g s j l).linearPullback (complexZeroSection n k))
      compat.logarithm
  · exact congrArg (fun g => g ∘ sectionInputMap (n := n) (k := k)) compat.lift
  · exact (H.section_domain i).symm ▸ X.point_admissible j

/-- Each slot uses the inverse image of the same original
room. Only the context needs positive order.
Source: `04-calculus.tex:185–241,1068–1105`, `05-elimination.tex:723–748`. -/
def RawStack.SectionOfLaws (_ : RawStack source Y B) : Prop :=
  (∀ i, ComplexDatumLaw (pullbackCore (Y i).core)) → (Move.section n).RawPull Y

theorem RawStack.section_of_listed
    (joint : JointGrowth.Recorded (pullbackCore (Y 0).core) (fun i => pullbackCore (Y i).core)) :
    (Move.section n).RawPull Y := by
  exact ⟨fun i => pullbackCore (Y i).core,H.section_compatible,H.section_domain,
    pullbackTree_positive H.ready.2.1,joint,fun i => Move.section_pull (Y i)⟩

#print axioms RawStack.section_domain
#print axioms RawStack.section_compatible
#print axioms Move.section_pull
#print axioms RawStack.section_of_listed

end Hilbert16.CleanRoom
