import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RelativeOccurrenceClocks
import Hilbert16.CleanRoom.Tools.RelativeRootArrays
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RootOccurrenceReceipt
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common stage of two retained insertions

The two real product rooms compose on the actual projected inputs.
The paired terminal arrays compose through their independent ordinary
projections and the retained scale nodes. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:43–48`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J : Endpoint source} {p : Retention X Y} {q : Retention Y J}

/-- The selected common rooms align at the same projected indices.
All real values and the signed arrays then compose. -/
theorem SameStage.compose {s t : ℕ → ℕ} (first : p.SameStage s) (second : q.SameStage t) :
    (p.compose q).SameStage (s ∘ t) := by
  obtain ⟨hs,oldAnchor,oldIndex,⟨r₁,hr₁,oldRoom⟩,oldArrays⟩ := first
  obtain ⟨ht,newAnchor,newIndex,⟨r₂,hr₂,newRoom⟩,newArrays⟩ := second
  refine ⟨hs.comp ht,?_,?_,⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩,?_⟩
  · filter_upwards [ht.tendsto_atTop.eventually oldAnchor,newAnchor] with a ha hb
    rw [Retention.compose_project,Function.comp_apply,hb]
    exact ha
  · filter_upwards [ht.tendsto_atTop.eventually oldIndex,newIndex] with a ha hb
    exact hb.trans ha
  · filter_upwards [ht.tendsto_atTop.eventually oldRoom,newRoom,newAnchor] with a old new anchor
    obtain ⟨ε₁,pos₁,f₁⟩ := old
    obtain ⟨ε₂,pos₂,f₂⟩ := new
    refine ⟨min ε₁ ε₂,lt_min pos₁ pos₂,?_⟩
    intro x ord free
    have onNew := f₂ x (ord.trans_le (min_le_right _ _)) (free.trans_le (min_le_right _ _))
    have ord' : dist (Y.field.ordinaryInput (q.project x)) Y.b < r₁ := by
      apply (dist_pi_lt_iff hr₁).mpr
      intro i
      change dist (q.project x (Fin.castAdd Y.k i)) (Y.b i) < r₁
      rw [Retention.project,Fin.append_left,← q.base i]
      exact (dist_le_pi_dist (J.field.ordinaryInput x) J.b (q.ordinary i)).trans_lt
        (ord.trans_le (min_le_left _ _))
    have free' : dist (Y.field.freeInput (q.project x)) (Y.field.freeInput (Y.anchors.point (t a))) < ε₁ := by
      rw [← anchor]
      apply (dist_pi_lt_iff pos₁).mpr
      intro i
      change dist (q.project x (Fin.natAdd Y.n i))
        (q.project (J.anchors.point a) (Fin.natAdd Y.n i)) < ε₁
      simp only [Retention.project,Fin.append_right]
      exact (dist_le_pi_dist (J.field.freeInput x) (J.field.freeInput (J.anchors.point a)) (q.free i)).trans_lt
        (free.trans_le (min_le_left _ _))
    have onOld := f₁ (q.project x) ord' free'
    rw [Retention.compose_project,Function.comp_apply]
    refine ⟨onNew.1,onOld.2.1,onNew.2.2.1.trans onOld.2.2.1,?_,?_⟩
    · intro i
      exact (onNew.2.2.2.1 (p.node i)).trans (onOld.2.2.2.1 i)
    · intro i
      have slot : (p.compose q).slot i = q.slot (p.slot i) := Fin.ext rfl
      rw [slot]
      exact (onNew.2.2.2.2 (p.slot i)).trans (onOld.2.2.2.2 i)
  · intro i
    apply (p.compose q).arrays_of_reindexSeries
    intro sign
    have slot : (p.compose q).slot i = q.slot (p.slot i) := Fin.ext rfl
    rw [slot,arrays.reindexSeries q (newArrays (p.slot i)) sign,
      arrays.reindexSeries p (oldArrays i) sign,p.reindexSeries_comp q (p.compose q) (fun _ => rfl) (fun _ => rfl)]

/-- The composite primitive uses the two literal occurrence tests
on the common original root. -/
theorem Primitive.compose_of_root_tests {s t : ℕ → ℕ} (first : p.Primitive s) (second : q.Primitive t)
    (rootTests : (p.compose q).CommonRootOccurrenceTests) : (p.compose q).Primitive (s ∘ t) := by
  obtain ⟨_,_,r,u,node,free,ordinary,eraseX,eraseJ,old,new⟩ := rootTests
  let same := first.2.2.2.1.compose second.2.2.2.1
  have pair := (p.compose q).relativePair_of_rootPairs r u node ordinary free eraseX eraseJ old new (s ∘ t) same
  exact (p.compose q).primitive_of_relativePair first.1 second.2.1
    (p.compose_passive q first.2.2.1 second.2.2.1) (s ∘ t) same pair

/-- A common primitive for the composite supplies the actual start
of a segment at the original chart. -/
theorem Primitive.composite_starts {s t : ℕ → ℕ} (first : p.Primitive s) (second : q.Primitive t)
    (rootTests : (p.compose q).CommonRootOccurrenceTests) : (p.compose q).LiteralStart (s ∘ t) := by
  have primitive := first.compose_of_root_tests second rootTests
  have same := primitive.2.2.2.1
  have pass := primitive.2.2.1
  have chronological : (p.compose q).chronological (s ∘ t) := by
    refine ⟨same,pass,0,zero_le_one,by omega,?_⟩
    rw [primitive.1,primitive.2.1]
    exact .nil
  have start₁ : X.first = X := by simp [Endpoint.first,primitive.1]
  have start₂ : J.first = J := by simp [Endpoint.first,primitive.2.1]
  refine Or.inr ⟨chronological,same.formulas,same.leading,?_⟩
  rw [start₁,start₂]
  exact ⟨p.compose q,s ∘ t,primitive,HEq.rfl,HEq.rfl,pass,rfl⟩

#print axioms SameStage.compose
#print axioms Primitive.compose_of_root_tests
#print axioms Primitive.composite_starts

end Hilbert16.CleanRoom.Retention
