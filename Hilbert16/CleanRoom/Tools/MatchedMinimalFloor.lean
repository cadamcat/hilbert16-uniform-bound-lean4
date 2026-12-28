import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MinimalFloorPlan
import Hilbert16.CleanRoom.Tools.PermittedAlong
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The single-residual plan on the already matched center clock

The coarse center output chooses completed reference records before
any floor realization. Its existing common clock is retained when
the one new independent degree of promotion is selected.
Source: `05-elimination.tex:636–673,836–845,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V : Endpoint source}

namespace FloorPlan

/-- The selected realization need only be found when a common clock
has already been supplied by the center output. -/
theorem exists_minimal_permitted (library : RelativePrimitiveLibrary source)
    (B : Segment X I V) (δ : NumericalWidth) (centers : List (ActiveCenter source))
    (matched : ∃ R : FloorPlan I, R.Permitted B centers) :
    ∃ R : FloorPlan I, R.Realizes B δ ∧ R.Permitted B centers ∧ R.OneResidual := by
  obtain ⟨R,U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u,v,t,hu,hv,ht,centerClock,eq,corr,room⟩ := matched
  let clock := I.indexAt V B.earlier ∘ v
  have strict : StrictMono clock := (Endpoint.indexAt_strictMono B.earlier).comp hv
  obtain ⟨Q,w,hw,sub,realizes,one,exactValue,row⟩ := selected_minimal_realization B δ clock strict
  refine ⟨Q,realizes,?_,one⟩
  apply Q.permitted_along_of_library B centers (v ∘ w) (hv.comp hw) _ _ library row realizes.1
  · intro a
    exact congrFun sub a
  · intro center mem
    obtain ⟨l,hl,e⟩ := centerClock center mem
    exact ⟨l ∘ w,hl.comp hw,fun a => e (w a)⟩

end FloorPlan

/-- Specialize the universal center assertion to a permitted one-residual
floor on its previously matched completed clock. -/
theorem CoarseOutput.at_matched_promotion_floor {i : Fin (X.d+1)} {δ : NumericalWidth}
    (h : CoarseOutput X i δ) (library : RelativePrimitiveLibrary source) :
    Reached source fun I => Reached source fun V =>
      ∃ (B : Segment X I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n+I.k))
        (plan : List (PendingStep I.m I.k)) (centers : List (ActiveCenter source))
        (R : FloorPlan I), B.committed i plan centers ∧ References B refs ∧
        R.Realizes B δ ∧ R.Permitted B centers ∧ R.OneResidual ∧
        R.OnChart fun J p s w => ∀ M order : ℕ,
          ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
            Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e r),
              CoarseMember i B plan family refs p s w M (max order 2) accuracy D C L := by
  apply Reached.elim h
  intro I hI
  apply I.reached
  apply Reached.elim hI
  intro V hV
  apply V.reached
  obtain ⟨B,r,refs,plan,centers,active,record,_,_,⟨old,_,permitted⟩,family⟩ := hV
  obtain ⟨R,realizes,matched,one⟩ := FloorPlan.exists_minimal_permitted library B δ centers ⟨old,permitted⟩
  exact ⟨B,r,refs,plan,centers,R,active,record,realizes,matched,one,family R realizes matched⟩

#print axioms FloorPlan.exists_minimal_permitted
#print axioms CoarseOutput.at_matched_promotion_floor

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- At the previously matched center clock the numerical selection is
fully supplied by the relative primitive library. -/
theorem PromotionCall.answer_of_library (Q : PromotionCall origin) (coarse : CoarseOutput Q.Z Q.j Q.θ)
    (library : RelativePrimitiveLibrary origin.prepared) (prepare : Q.PrepareReplay)
    (finish : Q.FinishReplay) : answer Q.X Q.i Q.mode := by
  have specialized := coarse.at_matched_promotion_floor library
  apply Reached.elim specialized
  intro I hI
  apply Reached.elim hI
  intro V hV
  obtain ⟨B,r,refs,plan,centers,floor,stored,record,realizes,matched,one,onChart⟩ := hV
  obtain ⟨family⟩ := prepare I V B r refs plan centers floor stored record realizes matched one onChart
  obtain ⟨a,prec,out⟩ := LiftRequest.corrected_single_promotion Q.available.2.2.1
    family.D family.C family.L family.R family.order family.powers family.mode family.width
    family.promotion family.moderate family.schur family.calibrated family.accuracy
  apply Reached.elim out
  intro E hE
  obtain ⟨V',M,profile,keeps,correction,moderate,invariant,bounds⟩ := hE
  obtain ⟨visible,nonzero,noncoarse⟩ := finish I V B r refs plan centers floor stored record
    realizes matched one family a prec E V' M profile keeps correction moderate invariant bounds
  have ask := Q.active.1
  cases mode : Q.mode with
  | zeros => exact (nonzero mode (mode ▸ ask)).elim
  | visible δ => exact visible
  | coarse δ =>
    have hAsk : asks Q.X Q.i (.coarse δ) := mode ▸ ask
    exact (noncoarse δ mode hAsk).elim

theorem promote_of_relativeLibrary (library : RelativePrimitiveLibrary origin.prepared)
    (prepare : ∀ Q : PromotionCall origin, Q.PrepareReplay)
    (finish : ∀ Q : PromotionCall origin, Q.FinishReplay) : Promote origin := by
  intro available X i r mode large active Z j l s w θ center _ coarse transverse
  let Q : PromotionCall origin := ⟨X,i,r,mode,available,large,active,Z,j,l,s,w,θ,center,transverse⟩
  exact Q.answer_of_library coarse library (prepare Q) (finish Q)

#print axioms PromotionCall.answer_of_library
#print axioms promote_of_relativeLibrary

end Hilbert16.CleanRoom.InductionCases
