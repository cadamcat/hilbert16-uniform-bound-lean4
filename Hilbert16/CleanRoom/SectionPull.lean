import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.OrdinaryPull
/-! # Restriction of every old raw to the ordinary zero section -/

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

end Hilbert16.CleanRoom
