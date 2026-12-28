import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Tools.PromotionPairedPhysicalReference
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.TrackedRegime
/-! # The prescribed transverse coordinate at the completed records

The reference at the desired transverse point uses every other
coordinate of the actual selected zero-section anchor. The common
real room of the earlier retest admits these matched points.
Source: `05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J I : Endpoint source}

namespace Endpoint

/-- Updating an ordinary coordinate keeps the entire free block and
tracks the old anchors when its new value tends to the base. -/
theorem ordinary_update_tracks (E : Endpoint source) {s : ℕ → ℕ} (hs : StrictMono s)
    (j : Fin E.n) {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 (E.b j))) :
    let x := fun i => Function.update (E.anchors.point (s i)) (Fin.castAdd E.k j) (w i)
    Tracks E.anchors.point E.b x s ∧ ∀ i, E.field.freeInput (x i) = E.field.freeInput (E.anchors.point (s i)) := by
  intro x
  have fixed (i : ℕ) (f : Fin E.k) : x i (Fin.natAdd E.n f) = E.anchors.point (s i) (Fin.natAdd E.n f) := by
    have ne : Fin.natAdd E.n f ≠ Fin.castAdd E.k j := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_natAdd,Fin.val_castAdd] at val
      omega
    exact Function.update_of_ne ne _ _
  refine ⟨⟨hs.tendsto_atTop,?_,?_⟩,fun i => funext (fixed i)⟩
  · rw [tendsto_pi_nhds]
    intro f
    by_cases eq : f = j
    · subst f
      simpa only [x,Function.update_self] using small
    · have ne := fun h : Fin.castAdd E.k f = Fin.castAdd E.k j => eq (Fin.castAdd_inj.mp h)
      have conv : Tendsto (fun i => E.anchors.point (s i) (Fin.castAdd E.k f)) atTop (𝓝 (E.b f)) :=
        ((tendsto_pi_nhds.mp E.anchors.ordinary_converges) f).comp hs.tendsto_atTop
      simpa only [x,Function.update_of_ne ne] using conv
  · intro ε hε
    exact Eventually.of_forall fun i f => by rw [fixed,sub_self,abs_zero]; exact hε

end Endpoint

namespace Retention

variable (p : Retention E D)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the corresponding ordinary position, the physical reference
points of both parents have matching retained coordinates and both
belong to their original common real room. All free inputs stay fixed. -/
theorem matched_ordinary_physical_points {t u v : ℕ → ℕ} (same : p.SameStage t)
    (hu : StrictMono u) (hv : StrictMono v) (clock : ∀ᶠ i in atTop, t (v i) = u i)
    (j : Fin E.n) {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 (E.b j))) :
    let x := fun i => Function.update (D.anchors.point (v i)) (Fin.castAdd D.k (p.ordinary j)) (w i)
    let y := fun i => Function.update (E.anchors.point (u i)) (Fin.castAdd E.k j) (w i)
    Tracks D.anchors.point D.b x v ∧ Tracks E.anchors.point E.b y u ∧
      (∀ᶠ i in atTop, x i ∈ D.field.core.realDomain) ∧ (∀ᶠ i in atTop, y i ∈ E.field.core.realDomain) ∧
      (∀ᶠ i in atTop, p.project (x i) = y i) ∧
      (∀ i, D.field.freeInput (x i) = D.field.freeInput (D.anchors.point (v i))) ∧
      ∀ i, E.field.freeInput (y i) = E.field.freeInput (E.anchors.point (u i)) := by
  intro x y
  obtain ⟨newTrack,newFree⟩ := D.ordinary_update_tracks hv (p.ordinary j) (by rwa [p.base j])
  obtain ⟨oldTrack,oldFree⟩ := E.ordinary_update_tracks hu j small
  have project : ∀ᶠ i in atTop, p.project (x i) = y i := by
    filter_upwards [hv.tendsto_atTop.eventually same.2.1,clock] with i hi hc
    have pos : p.position (Fin.castAdd E.k j) = Fin.castAdd D.k (p.ordinary j) := by simp [Retention.position]
    change p.project (Function.update (D.anchors.point (v i)) (Fin.castAdd D.k (p.ordinary j)) (w i)) = y i
    rw [← pos,p.project_update_PromotionPairedPhysicalReference,hi,hc]
  obtain ⟨r,hr,room⟩ := same.2.2.2.1
  have near := Metric.tendsto_nhds.mp newTrack.2.1 r hr
  have inner : ∀ᶠ i in atTop, x i ∈ D.field.core.realDomain ∧ y i ∈ E.field.core.realDomain := by
    filter_upwards [hv.tendsto_atTop.eventually room,near,project] with i hi hn hp
    obtain ⟨ε,hε,common⟩ := hi
    have hf : dist (D.field.freeInput (x i)) (D.field.freeInput (D.anchors.point (v i))) < ε := by rw [newFree i,dist_self]; exact hε
    change dist (D.field.ordinaryInput (x i)) D.b < r at hn
    exact ⟨(common (x i) hn hf).1,hp ▸ (common (x i) hn hf).2.1⟩
  exact ⟨newTrack,oldTrack,inner.mono fun _ h => h.1,inner.mono fun _ h => h.2,project,newFree,oldFree⟩

end Retention

namespace SectionOf

variable (h : SectionOf E J) (pick : J.Earlier I)

private theorem zeros_heq {a c : ℕ} (same : a = c) : HEq (0 : Space a) (0 : Space c) := by
  subst c
  rfl

/-- The selected zero-section parent has zero ordinary base. -/
theorem zero_parent_base (sec : SectionOf E J) : E.b = 0 := by
  have base := (Endpoint.restrict_base sec.2.2.2.1 sec.2.2.2.2).1
  exact eq_of_heq (base.trans (zeros_heq sec.1.symm))

/-- The physical reference is the actual parent anchor with its
transverse coordinate replaced. Every other coordinate is read
exactly from the selected lower anchor. -/
theorem physical_reference_update (tail : List Instruction)
    (steps : I.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (w : ℕ → ℝ) (a : ℕ) :
    Function.update (E.anchors.point (E.indexAt I (h.2.2.2.1.trans pick) a)) h.transverseIndex (w a) =
      Function.update (E.inputAt I (h.2.2.2.1.trans pick) (I.anchors.point a)) h.transverseIndex (w a) := by
  funext i
  rcases h.cases_index i with rfl | ⟨j,rfl⟩
  · simp
  simp only [Function.update_of_ne (h.ne_transverse j)]
  rw [Endpoint.inputAt_trans h.2.2.2.1 pick,Endpoint.indexAt_trans h.2.2.2.1 pick]
  change E.anchors.point (E.indexAt J h.2.2.2.1 (J.indexAt I pick a)) (h.inclusion j) =
    E.inputAt J h.2.2.2.1 (J.inputAt I pick (I.anchors.point a)) (h.inclusion j)
  rw [pick.select_only_anchors tail steps only]
  obtain ⟨_,_,_,read,_⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
  have pos : ((h.inclusion j).val < J.n ∧ j.val = (h.inclusion j).val) ∨
      (J.n < (h.inclusion j).val ∧ j.val+1 = (h.inclusion j).val) := by
    rw [h.inclusion_val]
    split <;> omega
  rw [read _ _ _ pos]
  exact Endpoint.restrict_anchors h.2.2.2.1 h.2.2.2.2 _ _ _ pos

end SectionOf

#print axioms Endpoint.ordinary_update_tracks
#print axioms Retention.matched_ordinary_physical_points
#print axioms SectionOf.physical_reference_update

end Hilbert16.CleanRoom
