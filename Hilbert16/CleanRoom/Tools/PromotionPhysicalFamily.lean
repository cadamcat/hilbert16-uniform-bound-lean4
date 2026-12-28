import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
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
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.PhysicalAxisOnClock
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalStart
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The fixed physical floor and the universal lower family

Use the completed records and the chosen center clocks of the
coarse output to place the physical reference. The exact numerical
plan obtained by restricting this physical realization is among the
permitted realizations of the lower assertion. Its universal
quantifier then fixes the profile and powers before the precision.
Source: `05-elimination.tex:636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The nonzero prescribed transverse height has one sign on a
cofinal part of any chosen reference clock. -/
theorem signed_floor_selection (u : ℕ → ℕ) :
    ∃ (sg : Bool) (a : ℕ → ℕ), StrictMono a ∧
      ∀ i, Q.w (u (a i)) = lateralSign sg * Q.θ.value (u (a i)) := by
  by_cases positive : ∃ᶠ i in atTop, 0 < Q.w (u i)
  · obtain ⟨a,ha,sign⟩ := extraction_of_frequently_atTop positive
    exact ⟨true,a,ha,fun i => by rw [Q.transverse.1,abs_of_pos (sign i)]; simp [lateralSign]⟩
  · have nz (i : ℕ) : Q.w (u i) ≠ 0 := by
      intro eq
      have h := Q.θ.positive (u i)
      rw [Q.transverse.1,eq,abs_zero] at h
      exact (lt_irrefl _ h)
    have negative : ∀ᶠ i in atTop, Q.w (u i) < 0 := by
      filter_upwards [not_frequently.mp positive] with i hi
      exact lt_of_le_of_ne (le_of_not_gt hi) (nz i)
    obtain ⟨N,hN⟩ := eventually_atTop.mp negative
    refine ⟨false,(fun i => i+N),fun _ _ h => Nat.add_lt_add_right h _,fun i => ?_⟩
    rw [Q.transverse.1,abs_of_neg (hN _ (Nat.le_add_left _ _))]
    simp [lateralSign]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The selected physical numerical frame and its restricted lower
floor are fixed before requesting any member of the lower family. -/
theorem physical_family (coarse : CoarseOutput Q.Z Q.j Q.θ)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) :
    Reached origin.prepared fun I => Reached origin.prepared fun V =>
      ∃ (B : Segment Q.Z I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n+I.k))
        (plan : List (PendingStep I.m I.k)) (centers : List (ActiveCenter origin.prepared))
        (H : Q.PhysicalCenter) (v : ℕ → ℕ) (G D : Endpoint origin.prepared) (sec : SectionOf G D)
        (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v) (sg : Bool),
        B.committed Q.j plan centers ∧ References B refs ∧ B.ReferenceAligned ∧
        PhysicalCenter.HasAxis Q H ∧ StrictMono v ∧ H.selection = B.clock ∘ v ∧ I.SelectedFields D v ∧
        (∀ a, |G.anchors.point a sec.transverseIndex| = Q.θ.value (B.clock (v a))) ∧
        (∀ a, G.anchors.point a sec.transverseIndex = Q.w (B.clock (v a))) ∧
        (∀ a, Q.w (B.clock (v a)) = lateralSign sg * Q.θ.value (B.clock (v a))) ∧
        (∃ (s : ℕ → ℕ), StrictMono s ∧ v = I.indexAt V B.earlier ∘ s) ∧
        (∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (old : SectionOf U K)
          (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
          (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G) ∧
        S.lower.Permitted B centers ∧
        S.lower.OnChart fun J p s w => ∀ M order : ℕ,
          ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
            Reached origin.prepared fun E => ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r),
              CoarseMember Q.j B plan family refs p s w M (max order 2) accuracy D C L := by
  apply Reached.elim coarse
  intro I hI
  apply I.reached
  apply Reached.elim hI
  intro V hV
  apply V.reached
  obtain ⟨B,r,refs,plan,centers,stored,record,aligned,literal,⟨old,_,permitted⟩,family⟩ := hV
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u,v,t,hu,hv,ht,centerClock,clock,corr,room⟩ := permitted
  obtain ⟨sg,pre,hpre,sign⟩ := Q.signed_floor_selection (B.clock ∘ I.indexAt V B.earlier ∘ v)
  let reference := I.indexAt V B.earlier ∘ v ∘ pre
  have href : StrictMono reference := (Endpoint.indexAt_strictMono B.earlier).comp (hv.comp hpre)
  obtain ⟨H',w,a,G,D',sec,ha,eq,hw,time,axis,fields,physical,signed,parent⟩ := Q.physical_start_receipt_on_clock B literal reference href
  obtain ⟨S⟩ := FloorPlan.physically_based_lower_plan B Q.θ w sec fields hw physical library retest Q.available.1
  let b := v ∘ pre ∘ a ∘ S.physical.extension.subsequence ∘ S.time
  have hb : StrictMono b := hv.comp (hpre.comp (ha.comp (S.physical.extension.strictMono.comp S.strict)))
  have sub : S.lower.extension.subsequence = I.indexAt V B.earlier ∘ b := by
    rw [S.clock]
    funext i
    exact congrFun eq (S.physical.extension.subsequence (S.time i))
  have perm : S.lower.Permitted B centers := by
    apply S.lower.permitted_along_near_of_library B centers b hb (fun i => congrFun sub i) _ library S.row.forget S.realizes.1
    intro center mem
    obtain ⟨l,hl,e⟩ := centerClock center mem
    exact ⟨l ∘ pre ∘ a ∘ S.physical.extension.subsequence ∘ S.time,hl.comp (hpre.comp (ha.comp (S.physical.extension.strictMono.comp S.strict))),
      fun i => e (pre (a (S.physical.extension.subsequence (S.time i))))⟩
  have fixedSign (i : ℕ) : Q.w (B.clock (w i)) = lateralSign sg * Q.θ.value (B.clock (w i)) := by
    rw [congrFun eq i]
    exact sign (a i)
  exact ⟨B,r,refs,plan,centers,H',w,G,D',sec,S,sg,stored,record,aligned,axis,hw,time,fields,physical,signed,fixedSign,
    ⟨v ∘ pre ∘ a,hv.comp (hpre.comp ha),eq⟩,parent,perm,family S.lower S.realizes perm⟩

#print axioms signed_floor_selection
#print axioms physical_family

end Hilbert16.CleanRoom.InductionCases.PromotionCall
