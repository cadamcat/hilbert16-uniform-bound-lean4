import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.RetestReselectedRoom
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.RoomSteps
/-! # The correction preserves the added free reference coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D I J : Endpoint source}

private theorem retained_free_index {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (same : HEq f g) (i : Fin a) (j : Fin a')
    (eq : i.val = j.val) : (f i).val = (g j).val := by
  subst a'
  subst c'
  obtain rfl := eq_of_heq same
  rw [Fin.ext eq]

/-- The free vector is determined by the retained free entries and the
added free entries. The identification is literal in the two free blocks. -/
theorem Retention.freeVector_eq_of_correction (p : Retention E D) (g : Retention I J)
    (oldDim : I.k = E.k) (newDim : J.k = D.k) (same : p.sameInsertion g)
    (x : Space (D.n+D.k)) (y : Space (J.n+J.k))
    (proj : ∀ (i : Fin I.k) (j : Fin E.k), i.val = j.val →
      I.field.freeInput (g.project y) i = E.field.freeInput (p.project x) j)
    (added : ∀ (i : Fin D.k) (j : Fin J.k), i.val = j.val → i ∉ range p.free →
      D.field.freeInput x i = J.field.freeInput y j) :
    (fun j : Fin J.k => D.field.freeInput x (Fin.cast newDim j)) = J.field.freeInput y := by
  funext j
  let i := Fin.cast newDim j
  by_cases kept : i ∈ range p.free
  · obtain ⟨l,hl⟩ := kept
    let l' : Fin I.k := Fin.cast oldDim.symm l
    have read := proj l' l rfl
    have atIndex : g.free l' = j := by
      apply Fin.ext
      exact (retained_free_index oldDim newDim same.2.1 l' l rfl).trans (congrArg Fin.val hl)
    simp only [RealPacketField.freeInput,Retention.project,Fin.append_right] at read
    rw [atIndex,hl] at read
    exact read.symm
  · exact added i j rfl kept

/-- The extra free coordinates of the primitive correction test are
exactly the coordinates outside its retained input projection. -/
theorem Retention.free_position_outside (g : Retention I J) {j : Fin J.k}
    (h : j ∉ range g.free) : Fin.natAdd J.n j ∉ range g.position := by
  rintro ⟨i,eq⟩
  induction i using Fin.addCases with
  | left l =>
    have v := congrArg Fin.val eq
    simp only [Retention.position,Fin.addCases_left,Fin.val_castAdd,Fin.val_natAdd] at v
    omega
  | right l =>
    apply h
    refine ⟨l,Fin.ext ?_⟩
    have v := congrArg Fin.val eq
    simp only [Retention.position,Fin.addCases_right,Fin.val_natAdd] at v
    omega

/-- Given the corrected primitive input vector, the entire current
free room admits the corrected free inputs eventually, because all
explicit cuts admit the actual old corrected free projection. -/
theorem Retention.corrected_room_of_initial_free (p : Retention E D) (first : D.first = J)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
    (x : ℕ → Space (D.n+D.k))
    (initial : ∀ a, (fun j : Fin J.k => D.field.freeInput (x a)
      (Fin.cast (by rw [← first]; exact D.first_k) j)) ∈ J.field.core.freeDomain)
    (old : ∀ a, p.FreeAdmitted (x a))
    (small : Tendsto (fun a => x a - D.anchors.point a) atTop (𝓝 0)) :
    ∀ᶠ a in atTop, x a ∈ D.field.core.realDomain := by
  have hk : J.k = D.k := by rw [← first]; exact D.first_k
  have domain := D.history.chain.initialFreeDomain_heq
  change HEq D.history.chain.initialFreeDomain D.first.field.core.freeDomain at domain
  rw [first] at domain
  have transport {a a' : ℕ} (eq : a'=a) {U : Set (Space a)} {V : Set (Space a')} (h : HEq U V) :
      U = (fun x : Space a => fun j : Fin a' => x (Fin.cast eq j)) ⁻¹' V := by
    subst a'
    obtain rfl := eq_of_heq h
    rfl
  have initialRoom := transport hk domain
  have tube := D.history.chain.tubeKept _ cuts
  have ord : Tendsto (fun a => D.field.ordinaryInput (x a)) atTop (𝓝 D.b) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_pi_nhds.mp small (Fin.castAdd D.k j)).add (tendsto_pi_nhds.mp D.anchors.ordinary_converges j)
    simpa only [Pi.sub_apply,Pi.zero_apply,sub_add_cancel,zero_add,RealPacketField.ordinaryInput] using h
  have near (j : Fin D.k) : Tendsto (fun a => x a (Fin.natAdd D.n j) - D.anchors.point a (Fin.natAdd D.n j)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp small _
  have allNear : ∀ᶠ a in atTop, ∀ j : Fin D.k,
      |x a (Fin.natAdd D.n j) - D.anchors.point a (Fin.natAdd D.n j)| ≤ 1 := by
    apply eventually_all.mpr
    intro j
    exact ((near j).abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))).mono fun _ h => h.le
  filter_upwards [tube D.anchors 1,allNear,ord.eventually (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)] with a access near ordinary
  apply (D.field.core.real_domain_product _).mpr
  refine ⟨ordinary,access (D.field.freeInput (x a)) ?_ near ?_⟩
  · rw [initialRoom]
    exact initial a
  · unfold Retention.FreeAdmitted at old
    have read := old a
    rw [show E.field.freeInput (p.project (x a)) = D.field.freeInput (x a) ∘ p.free from by funext j; simp [Retention.project,RealPacketField.freeInput,Function.comp_apply]] at read
    exact read

#print axioms Retention.freeVector_eq_of_correction
#print axioms Retention.corrected_room_of_initial_free

end Hilbert16.CleanRoom
