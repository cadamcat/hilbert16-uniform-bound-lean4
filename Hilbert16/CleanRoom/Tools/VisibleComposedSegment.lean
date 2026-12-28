import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RecipeStartCompose
import Hilbert16.CleanRoom.Tools.RepeatedStartAncestor
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The calculation composed of a prefix and a visible response

A visible response of the end of a completed prefix starts on a retest of that
end. The retest contains, at the matching position, a retest of the start of
the prefix; the prefix is replayed there and the response follows. The composed
calculation starts on a start of the same kind and is admissible. Two facts are
named here and proved elsewhere: the primitive comparisons of the first charts
compose, and the bounded backgrounds of the replayed stages are those of the old
stages. Source: `05-elimination.tex:69–98,233–269,793–816,1022–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Two front starts give one for the composite comparison: the front chart of
the first start is replayed by the receipts of the second.
Source: `04-calculus.tex:95–109,1107–1137`, `05-elimination.tex:35–48,233–239,254–262`. -/
def FirstChartsCompose (source : RootCertificate P A) : Prop :=
  ∀ {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) {s t : ℕ → ℕ},
    p.SameStage s → q.SameStage t → p.Passive → q.Passive → p.RepeatsSteps s → q.RepeatsSteps t →
    p.FrontStart → q.FrontStart → (p.compose q).FrontStart

/-- A bounded background which a residual does not reach on an old stage is not
reached on the paired stage of a replay with added ordinary inputs.
Source: `05-elimination.tex:100–118,233–269,295–332`. -/
def ReplayBackgrounds (source : RootCertificate P A) : Prop :=
  ∀ {X I E J K : Endpoint source} (B : Segment X I E) (C : Segment X J K) (p : Retention E K)
    (q : Retention I J) {skip : ℕ}, p.StageReceipts skip → p.sameInsertion q →
    C.retention = B.retention.compose q →
    List.Forall₂ (LiftedReplay source (K.n-E.n) q.free) B.changes C.changes →
    (∀ i c, B.changes[i]? = some c → B.validChange i c) → p.StageBackgrounds B C

variable {source : RootCertificate P A}

namespace Retention

variable {X D J : Endpoint source}

/-- Two visible starts compose. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`. -/
theorem RepeatedStart.compose_with (firsts : FirstChartsCompose source) {p : Retention X D}
    {q : Retention D J} {s t : ℕ → ℕ} (first : p.RepeatedStart s) (second : q.RepeatedStart t) :
    (p.compose q).RepeatedStart (s ∘ t) := by
  rcases first with ⟨same,hp,hs⟩ | ⟨stage,pass,steps,formulas,leading,prim⟩
  · subst same
    obtain rfl := eq_of_heq hp
    subst hs
    rw [identity_compose]
    exact second
  rcases second with ⟨same,hq,ht⟩ | ⟨stage',pass',steps',_,_,prim'⟩
  · subst same
    obtain rfl := eq_of_heq hq
    subst ht
    rw [compose_identity]
    exact .inr ⟨stage,pass,steps,formulas,leading,prim⟩
  have composite := stage.compose stage'
  exact .inr ⟨composite,p.compose_passive q pass pass',steps.compose steps' stage',composite.formulas,
    composite.leading,firsts p q stage stage' pass pass' steps steps' prim prim'⟩

/-- Every index is a retained position of the identity comparison. -/
theorem identity_position_mem (X : Endpoint source) (j : Fin (X.n+X.k)) :
    j ∈ range (Retention.identity X).position := by
  refine ⟨j,?_⟩
  induction j using Fin.addCases with
  | left i =>
    simp only [Retention.position,Fin.addCases_left]
    rfl
  | right i =>
    simp only [Retention.position,Fin.addCases_right]
    rfl

end Retention

namespace Segment

variable {X I E E' : Endpoint source}

theorem extend_shape_length (V : Segment X I E) (S : Segment E E E') :
    V.shape.length ≤ (V.extend S).shape.length := by
  unfold shape
  rw [extend_changes,List.filterMap_append,List.length_append]
  omega

end Segment

open Retention in
/-- A completed admissible prefix with a visible start, followed by an
admissible response with a visible start of its end, gives one admissible
calculation of the start of the prefix, with a visible start and with the
changes of the prefix in front.
Source: `05-elimination.tex:69–98,233–269,793–816,1022–1036`. -/
theorem composed_visible_segment (calculus : Packages.FormulaPacketClosure source)
    (firsts : FirstChartsCompose source) (backgrounds : ReplayBackgrounds source)
    {X I E I' E' : Endpoint source} (C : Segment X I E)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) (active : 0 < C.shape.length)
    (recipe : C.retention.RepeatedStart C.clock)
    (S : Segment E I' E') (validS : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (start : S.retention.RepeatedStart S.clock) :
    ∃ (J : Endpoint source) (V : Segment X J E'),
      V.retention.RepeatedStart V.clock ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      0 < V.shape.length := by
  rcases start with ⟨same,hp,hs⟩ | ⟨stage,pass,steps,_,_,primitive⟩
  · subst same
    have plain : S.retention = Retention.identity E := eq_of_heq hp
    refine ⟨I,C.extend S.suffix,recipe,?_,?_⟩
    · apply Segment.extend_valid_retested C S active valid validS
      intro j fresh
      rw [plain] at fresh
      exact (fresh (identity_position_mem E j)).elim
    · exact active.trans_le (C.extend_shape_length S.suffix)
  obtain ⟨J,before,q,t,skip,qstart,insertion,length,_,_,_,receiptP,selectedP,_⟩ :=
    RepeatedStart.ancestor stage pass steps primitive C.earlier
  have compStart : (C.retention.compose q).RepeatedStart (C.clock ∘ t) := recipe.compose_with firsts qstart
  obtain ⟨V,ret,clock,_,pairs⟩ :=
    receiptP.replayed_segment selectedP C before length q compStart.starts
  have validV := receiptP.lifted_admission C V length q insertion ret pairs valid calculus
    (backgrounds C V S.retention q receiptP insertion ret pairs valid)
  refine ⟨J,V.extend S.suffix,?_,?_,?_⟩
  · change V.retention.RepeatedStart V.clock
    rw [ret,clock]
    exact compStart
  · exact replayed_extend_valid C V S q pass insertion ret pairs active validV validS
  · have shapes := LiftedRetestedChange.shape_length (pairs.imp fun _ _ h => h.1)
    refine lt_of_lt_of_le ?_ (V.extend_shape_length S.suffix)
    unfold Segment.shape at active ⊢
    omega

#print axioms Retention.RepeatedStart.compose_with
#print axioms Retention.identity_position_mem
#print axioms Segment.extend_shape_length
#print axioms composed_visible_segment

end Hilbert16.CleanRoom
