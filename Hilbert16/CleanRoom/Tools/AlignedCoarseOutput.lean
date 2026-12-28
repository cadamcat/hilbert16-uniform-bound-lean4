import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseFloorSize
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CoarseImmediate
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedLeadingSize
import Hilbert16.CleanRoom.ReverseKept
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The completed reference in the coarse output

The active block's start anchors are chosen at its completed hits.
The ordinary and free reference values seen by the numerical floor
are therefore the same values measured by subsequent members of the
coarse family. Source: `05-elimination.tex:388–401,636–649,836–845,1009–1012`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V : Endpoint source}



/-- A coarse output with the active start references already chosen
at the completed hits, before the width and all accuracy requests. -/
def AlignedCoarseOutput (X : Endpoint source) (i : Fin (X.d + 1)) (δ : NumericalWidth) : Prop :=
  Reached source fun I => Reached source fun V =>
    ∃ (B : Segment X I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n + I.k))
      (plan : List (PendingStep I.m I.k)) (centers : List (ActiveCenter source)),
      B.committed i plan centers ∧ References B refs ∧ B.ReferenceAligned ∧
      B.retention.LiteralStart B.clock ∧
      (∃ R : FloorPlan I, R.Realizes B δ ∧ R.Permitted B centers) ∧
      ∀ R : FloorPlan I, R.Realizes B δ → R.Permitted B centers → R.OnChart fun J p s w =>
        ∀ M order : ℕ, ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
          Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e r),
            CoarseMember i B plan family refs p s w M (max order 2) accuracy D C L


theorem AlignedCoarseOutput.forget {i : Fin (X.d+1)} {δ : NumericalWidth} (h : AlignedCoarseOutput X i δ) : CoarseOutput X i δ := h

variable {i : Fin (X.d + 1)} {δ : NumericalWidth}

theorem aligned_coarse_identity_of_room (calculus : Packages.FormulaPacketClosure source)
    (small : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible δ (X.leadingSize i nz))
    (existsFloor : ∃ R : FloorPlan X, R.Realizes (Segment.identity X) δ ∧
      R.Permitted (Segment.identity X) [])
    (realize : ∀ R : FloorPlan X, R.Realizes (Segment.identity X) δ →
      R.Permitted (Segment.identity X) [] → R.initialRoom) :
    AlignedCoarseOutput X i δ := by
  apply X.reached
  apply X.reached
  obtain ⟨active, record⟩ := Segment.identity_committed X i
  refine ⟨Segment.identity X, 0, (Layout.identity X).records, [], [], active, record, Segment.identity_referenceAligned X,
    Or.inl ⟨rfl, HEq.rfl, rfl⟩, existsFloor, ?_⟩
  intro R ok permitted
  obtain ⟨U, d, Y, B, H, p, t, strict, node, free, ord, points, scales, added, start,
    reg, width, room⟩ := realize R ok permitted
  refine ⟨U, d, Y, B, H, p, t, strict, node, free, ord, points, scales, added, start,
    reg, width, ?_⟩
  have literal := start
  let start := start.starts
  intro w same new moderate M order
  have negligible (nz' : ¬ (H.endpoint.slots (p.slot i)).core.tree.array.IsZero) :
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |H.endpoint.leadingSize (p.slot i) nz' a| ≤ w.current H.endpoint (B.point a) ^ N := by
    have nz : ¬ (X.slots i).core.tree.array.IsZero := fun h => nz' (start.formal_zero h)
    obtain ⟨_, bound⟩ := ok.negligible_leading strict start reg width new same nz (small nz)
    exact bound
  obtain ⟨D, family⟩ := start.identity_family calculus literal i new negligible
    (room w same new moderate) M (max order 2)
  exact ⟨D, .nil, family⟩


namespace InductionCases

theorem aligned_coarse_of_selected_leading (calculus : Packages.FormulaPacketClosure source)
    (retest : Retests source) (insert : InsertFloor source) (room : InitialRoom source)
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (s : ℕ → ℕ) (hs : StrictMono s) (positive : 0 < s 0)
    (small : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible (alongFloor δ s hs) (X.leadingSize i nz ∘ s)) : AlignedCoarseOutput X i δ := by
  let V := X.select s hs
  let B := Segment.selectPrefix X s hs
  apply X.reached
  apply V.reached
  obtain ⟨committed,refs⟩ := Segment.selectPrefix_committed X i s hs
  refine ⟨B,0,(Layout.identity X).records,[],[],committed,refs,Segment.selectPrefix_referenceAligned X s hs,
    Or.inl ⟨rfl, HEq.rfl, rfl⟩,?_,?_⟩
  · obtain ⟨R,ok,permit⟩ := insert retest V (alongFloor δ s hs)
    exact ⟨R.fromSelected hs,R.fromSelected_realizes hs δ ok,R.fromSelected_permitted hs permit⟩
  intro R ok permit
  obtain ⟨u,v,hu,hv,sync,perm⟩ := R.selectReferences_permitted hs permit
  let R' := R.selectReferences u hu
  have realize := R.selectReferences_realizes hs δ ok u hu
  have onChart := room retest X δ R' realize perm
  apply R.selectReferences_onChart u hu
  obtain ⟨U,d,Y,D,H,p,t,ht,node,free,ordinary,points,scales,added,start,reg,width,all⟩ := onChart
  refine ⟨U,d,Y,D,H,p,t,ht,node,free,ordinary,points,scales,added,start,reg,width,?_⟩
  intro w same new moderate M order
  have sync' : R'.extension.subsequence ∘ t = s ∘ (v ∘ t) := congrArg (· ∘ t) sync
  have literal : p.LiteralStart (s ∘ (v ∘ t)) := sync' ▸ start
  let start := start.starts
  have start' : p.Starts (s ∘ (v ∘ t)) := literal.starts
  have negligible (nz' : ¬ (H.endpoint.slots (p.slot i)).core.tree.array.IsZero) :
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |H.endpoint.leadingSize (p.slot i) nz' a| ≤ w.current H.endpoint (D.point a) ^ N := by
    have nz : ¬ (X.slots i).core.tree.array.IsZero := fun h => nz' (start.formal_zero h)
    obtain ⟨_,read⟩ := start'.leading_size nz
    obtain ⟨L,_,_,_,powers⟩ := realize.powers
    intro N
    filter_upwards [read, ht.tendsto_atTop.eventually powers,
      (hv.comp ht).tendsto_atTop.eventually (small nz (L * (2*N))),
      reg.square_le new same.symm,width] with a reading power bound comparison value
    change ‖X.leadingSize i nz (s (v (t a)))‖ ≤ δ.value (s (v (t a))) ^ (L * (2*N)) at bound
    rw [Real.norm_eq_abs,pow_mul] at bound
    have lower : δ.value (s (v (t a))) ^ L ≤ R'.value (t a) := by
      have eq := congrFun sync' a
      change R'.extension.subsequence (t a) = s (v (t a)) at eq
      have lower := power.1
      change δ.value (R'.extension.subsequence (t a)) ^ L ≤ R'.value (t a) at lower
      rwa [eq] at lower
    have upper := bound.trans (pow_le_pow_left₀ (pow_pos (δ.positive _) _).le lower _)
    rw [pow_mul, ← value] at upper
    rw [reading]
    exact upper.trans (pow_le_pow_left₀ (sq_nonneg _) comparison N)
  rw [sync']
  obtain ⟨profile,members⟩ := start'.selected_family hs (hv.comp ht) positive literal calculus i w new negligible
    (all w same new moderate) M (max order 2)
  exact ⟨profile,.nil,members⟩


end InductionCases

#print axioms Segment.Plain.referenceAligned
#print axioms Segment.identity_referenceAligned
#print axioms Segment.selectPrefix_referenceAligned
#print axioms AlignedCoarseOutput.forget
#print axioms aligned_coarse_identity_of_room
#print axioms InductionCases.aligned_coarse_of_selected_leading

end Hilbert16.CleanRoom
