import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.NamedCorrectionRegime
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.RoomSteps
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
/-! # A completed correction replayed on a chart whose first chart is a refined start

A correction moves the anchors by offsets which tend to zero and fix the
original free inputs. Replayed on a later chart whose explicit cuts admit
the old free room and whose first chart contains the unit slice about its
reference, the corrected points lie eventually in its real domain: the free
inputs of the corrected points stay within distance one of the reference
with the original free inputs fixed, and the ordinary inputs approach the
base. They then contain an actual regime.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:598–605,654–656,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D}

/-- The corrected points lie eventually in the real domain when their
free inputs lie eventually in the free domain of the first chart. -/
theorem corrected_room_of_eventual_free (p : Retention E D)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
    (x : ℕ → Space (D.n+D.k))
    (initial : ∀ᶠ a in atTop, (fun j : Fin D.first.k => D.field.freeInput (x a)
      (Fin.cast D.first_k j)) ∈ D.first.field.core.freeDomain)
    (old : ∀ a, p.FreeAdmitted (x a))
    (small : Tendsto (fun a => x a - D.anchors.point a) atTop (𝓝 0)) :
    ∀ᶠ a in atTop, x a ∈ D.field.core.realDomain := by
  have hk : D.first.k = D.k := D.first_k
  have domain := D.history.chain.initialFreeDomain_heq
  change HEq D.history.chain.initialFreeDomain D.first.field.core.freeDomain at domain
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
  filter_upwards [tube D.anchors 1,allNear,initial,
    ord.eventually (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)]
    with a access near start ordinary
  apply (D.field.core.real_domain_product _).mpr
  refine ⟨ordinary,access (D.field.freeInput (x a)) ?_ near ?_⟩
  · rw [initialRoom]
    exact start
  · unfold Retention.FreeAdmitted at old
    have read := old a
    rw [show E.field.freeInput (p.project (x a)) = D.field.freeInput (x a) ∘ p.free from by
      funext j; simp [Retention.project,RealPacketField.freeInput,Function.comp_apply]] at read
    exact read

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a chart whose explicit cuts admit the old free room and whose first
chart contains the unit slice about its reference, the replayed corrected
points contain an actual regime. -/
theorem exists_correction_regime_of_slice
    (offset : ℕ → Space (E.n+E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (ok : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    {sub : ℕ → ℕ} (same : p.SameStage sub)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
    (slice : D.FirstSlice) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ RegimeAt D.field.core (fun a =>
      D.anchors.point (t a) + p.liftCorrection (offset (sub (t a)))) := by
  let E' := E.adjustCoordinates offset small fixed ok
  let x (a : ℕ) := D.anchors.point a + p.liftCorrection (offset (sub a))
  have exactHit (a : ℕ) : p.project (x a) = E'.anchors.point (sub a) := by
    rw [show E'.anchors.point = ok.choose.point from rfl,ok.choose_spec]
    change p.project (D.anchors.point a + p.liftCorrection (offset (sub a))) = _
    rw [p.project_add,hit a,p.project_liftCorrection]
  have oldAdmit (a : ℕ) : p.FreeAdmitted (x a) := by
    unfold Retention.FreeAdmitted
    rw [exactHit a]
    exact ((E'.field.core.real_domain_product _).mp (E'.anchors.admissible _)).2
  have close : Tendsto (fun a => x a - D.anchors.point a) atTop (𝓝 0) := by
    have eq (a : ℕ) : x a - D.anchors.point a = p.liftCorrection (offset (sub a)) := by
      change D.anchors.point a + p.liftCorrection (offset (sub a)) - D.anchors.point a = _
      exact add_sub_cancel_left _ _
    simp only [eq]
    exact p.liftCorrection_tendsto (s := offset ∘ sub) (small.comp same.1.tendsto_atTop)
  let h := D.first_earlier_active
  have hk : D.first.k = D.k := D.first_k
  obtain ⟨hk',flow⟩ := Endpoint.inputAt_free h
  have tr := h.tracks_anchors
  have shift : Tendsto (fun a => p.liftCorrection (offset (sub a))) atTop (𝓝 0) :=
    p.liftCorrection_tendsto (s := offset ∘ sub) (small.comp same.1.tendsto_atTop)
  have shiftSmall : ∀ᶠ a in atTop, ∀ j : Fin D.k, |p.liftCorrection (offset (sub a)) (Fin.natAdd D.n j)| < 1 / 2 := by
    apply eventually_all.mpr
    intro j
    have c := (tendsto_pi_nhds.mp shift (Fin.natAdd D.n j)).abs
    rw [Pi.zero_apply,abs_zero] at c
    exact c.eventually (gt_mem_nhds (by norm_num))
  have initial : ∀ᶠ a in atTop, (fun j : Fin D.first.k => D.field.freeInput (x a)
      (Fin.cast D.first_k j)) ∈ D.first.field.core.freeDomain := by
    filter_upwards [tr.1.eventually slice,tr.2.2 (1/2) (by norm_num),shiftSmall] with a sl trk sh
    apply sl
    · apply (dist_pi_lt_iff one_pos).mpr
      intro j
      have t := trk j
      have f := flow (D.anchors.point a) (Fin.cast hk j)
      simp only [Fin.cast_cast,Fin.cast_eq_self] at f
      rw [Function.comp_apply,f] at t
      have s := sh (Fin.cast hk j)
      rw [Real.dist_eq]
      change |(D.anchors.point a + p.liftCorrection (offset (sub a))) (Fin.natAdd D.n (Fin.cast hk j)) -
        D.first.anchors.point (D.first.indexAt D h a) (Fin.natAdd D.first.n j)| < 1
      rw [Pi.add_apply]
      have tri := abs_add_le (D.anchors.point a (Fin.natAdd D.n (Fin.cast hk j)) -
        D.first.anchors.point (D.first.indexAt D h a) (Fin.natAdd D.first.n j))
        (p.liftCorrection (offset (sub a)) (Fin.natAdd D.n (Fin.cast hk j)))
      have e : D.anchors.point a (Fin.natAdd D.n (Fin.cast hk j)) -
          D.first.anchors.point (D.first.indexAt D h a) (Fin.natAdd D.first.n j) +
          p.liftCorrection (offset (sub a)) (Fin.natAdd D.n (Fin.cast hk j)) =
          D.anchors.point a (Fin.natAdd D.n (Fin.cast hk j)) +
          p.liftCorrection (offset (sub a)) (Fin.natAdd D.n (Fin.cast hk j)) -
          D.first.anchors.point (D.first.indexAt D h a) (Fin.natAdd D.first.n j) := by ring
      rw [e] at tri
      have t' : |D.anchors.point a (Fin.natAdd D.n (Fin.cast hk j)) -
          D.first.anchors.point (D.first.indexAt D h a) (Fin.natAdd D.first.n j)| < 1/2 := by
        have := t
        simpa [Fin.cast_eq_self] using this
      linarith
    · intro i
      obtain ⟨hkk,oldSame⟩ := h.oldFree
      have pos : Fin.cast hk (D.first.oldFree i) = D.oldFree i := by
        rw [← oldSame i]
      change (D.anchors.point a + p.liftCorrection (offset (sub a))) (Fin.natAdd D.n (Fin.cast hk (D.first.oldFree i))) =
        D.first.anchors.point (D.first.indexAt D h a) (Fin.natAdd D.first.n (D.first.oldFree i))
      rw [pos,Pi.add_apply,p.liftCorrection_fixedOriginal _ (fixed _) i,add_zero]
      exact (h.anchor_original_free a i).symm
  have mem := p.corrected_room_of_eventual_free cuts x initial oldAdmit close
  obtain ⟨N₀,late⟩ := eventually_atTop.mp mem
  let f (a : ℕ) := a + N₀
  have hf : StrictMono f := fun _ _ hab => Nat.add_lt_add_right hab _
  obtain ⟨t,ht,W,points⟩ := Hilbert16.EliminationCharts.packet_perturbation_regime
    (reindex D.anchors f hf) (x ∘ f) (fun a => late (a + N₀) (Nat.le_add_left _ _))
    (close.comp hf.tendsto_atTop)
  let t' := f ∘ t
  have ht' : StrictMono t' := hf.comp ht
  have reg : RegimeAt D.field.core (fun a => D.anchors.point (t' a) + p.liftCorrection (offset (sub (t' a)))) :=
    ⟨W,funext points⟩
  exact ⟨t',ht',reg⟩

#print axioms corrected_room_of_eventual_free
#print axioms exists_correction_regime_of_slice

end Hilbert16.CleanRoom.Retention
