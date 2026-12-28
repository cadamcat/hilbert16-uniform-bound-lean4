import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.RoomSteps
import Hilbert16.CleanRoom.Transport
/-! # Exact preimage cuts and the power room on one matched history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

/-- The matched product cut may be chosen as the full preimage of the
old cut in the current room. This preserves the entire added free
slice whose retained inputs lie in the old cut. -/
theorem Retention.narrow_rooms_exact (p : Retention E D) {sub : ℕ → ℕ}
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Inside E.field.core U W)
    (anchors : ∀ a, E.anchors.point a ∈ productSet U W) :
    let V := D.field.core.ordinaryDomain ∩ (fun x : Space D.n => x ∘ p.ordinary) ⁻¹' U
    let W' := D.field.core.freeDomain ∩ (fun x : Space D.k => x ∘ p.free) ⁻¹' W
    (∀ i, Inside (D.slots i).core V W') ∧
      MapsTo (fun x => x ∘ p.ordinary) V U ∧ MapsTo (fun x => x ∘ p.free) W' W ∧
      (∀ a, D.anchors.point a ∈ productSet V W') ∧
      Stage.cuttable D.slots V W' := by
  intro V W'
  let C := D.field.core
  have contOrd : Continuous (fun x : Space D.n => x ∘ p.ordinary) :=
    continuous_pi fun i => continuous_apply (p.ordinary i)
  have contFree : Continuous (fun x : Space D.k => x ∘ p.free) :=
    continuous_pi fun i => continuous_apply (p.free i)
  have inside (j : Fin (D.d+1)) : Inside (D.slots j).core V W' := by
    refine ⟨C.ordinaryDomain_open.inter (cut.1.preimage contOrd),?_,
      C.freeDomain_open.inter (cut.2.2.1.preimage contFree),?_⟩
    · refine ⟨C.ordinary_contains,?_⟩
      change D.b ∘ p.ordinary ∈ U
      rw [show D.b ∘ p.ordinary = E.b from funext p.base]
      exact cut.2.1
    · intro x hx
      rw [D.history.slot_domain j]
      exact (C.real_domain_product x).mpr ⟨hx.1.1,hx.2.1⟩
  have points (a : ℕ) : D.anchors.point a ∈ productSet V W' := by
    have old := anchors (sub a)
    rw [← hit a] at old
    have original : (fun i => D.anchors.point a (Fin.castAdd D.k i)) ∘ p.ordinary ∈ U ∧
        (fun i => D.anchors.point a (Fin.natAdd D.n i)) ∘ p.free ∈ W := by
      simpa only [productSet, Set.mem_ofPred, Retention.project, Fin.append_left, Fin.append_right,
        Function.comp_def] using old
    have present := (C.real_domain_product _).mp (D.anchors.admissible a)
    exact ⟨⟨present.1,original.1⟩,⟨present.2,original.2⟩⟩
  exact ⟨inside,fun _ h => h.2,fun _ h => h.2,points,D.history.restrictions V W' (inside 0) points⟩

/-- An explicit matched cut preserves the tube of every admitted
retained free point, provided the old cut contains that projection. -/
theorem Retention.narrow_tube (p : Retention E D) {U : Set (Space D.n)}
    {W : Set (Space E.k)} {J₀ : Set (Space D.k)} {old old' : Space D.k → Prop}
    (h : TubeKept J₀ old D.field.core) (shrink : ∀ v, old' v → old v)
    (cut : Stage.cuttable D.slots U (D.field.core.freeDomain ∩ (fun x => x ∘ p.free) ⁻¹' W))
    (admit : ∀ v, old' v → v ∘ p.free ∈ W) :
    TubeKept J₀ old' (Stage.cut D.slots U _ cut 0).core := by
  exact tube_after_narrow U _ cut h shrink fun v hv ho => ⟨hv,admit v ho⟩

private theorem retained_index_value {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g)
    (i : Fin a) (j : Fin a') (eq : i.val = j.val) : (f i).val = (g j).val := by
  subst a'
  subst c'
  obtain rfl := eq_of_heq h
  rw [Fin.ext eq]

/-- The primitive power room at a matched reference point is inherited
by the final retested chart. Its old free coordinates may have been
corrected; only the added free coordinates and the common root index
need to match the primitive reference. -/
theorem Retention.addedPowerRoom_of_tube {p : Retention E D} {g : Retention E.first J}
    {u v w anchors : ℕ → ℕ} {r : ℕ → ℝ} (hk : J.k = D.k)
    (free : HEq p.free g.free) (matchClock : ∀ a, J.index (u a) = E.index (v a))
    (hw : StrictMono w) (same : p.SameStage anchors) (kept : p.KeepsAddedAt J (u ∘ w))
    (limit : Tendsto r atTop (𝓝 0)) (pos : ∀ a, 0 < r a)
    (initial : AddedRoomAlong E J g u v r)
    (tube : TubeKept ((fun x : Space D.k => fun j : Fin J.k => x (Fin.cast hk j)) ⁻¹' J.field.core.freeDomain)
      (fun x => x ∘ p.free ∈ E.field.core.freeDomain) D.field.core) : p.AddedPowerRoom r := by
  obtain ⟨c,hc,pw,hpw,room⟩ := initial
  have sync : ∀ᶠ a in atTop, anchors a = v (w a) := by
    filter_upwards [same.2.2.1] with a ha
    apply E.history.strict.injective
    exact ha.symm.trans ((kept a).1.trans (matchClock (w a)))
  have tiny : Tendsto (fun a => c * r (D.index a) ^ pw) atTop (𝓝 0) := by
    have h := ((limit.comp D.history.strict.tendsto_atTop).pow pw).const_mul c
    change Tendsto (fun a => c * r (D.history.index a) ^ pw) atTop (𝓝 0)
    simpa only [zero_pow (by omega : pw ≠ 0),mul_zero,Function.comp_apply] using h
  have retained (i : Fin E.k) (j : Fin E.first.k) (h : i.val = j.val) :
      (p.free i).val = (g.free j).val := retained_index_value E.first_k.symm hk.symm free i j h
  refine ⟨c,hc,pw,hpw,?_⟩
  filter_upwards [tube D.anchors 1,hw.tendsto_atTop.eventually room,same.2.1,sync,
    tiny.eventually (gt_mem_nhds one_pos)] with a access inside projected clock small x near fixed
  have oldEq : x ∘ p.free = E.field.freeInput (E.anchors.point (v (w a))) := by
    funext j
    have h := congrFun projected (Fin.natAdd E.n j)
    rw [Retention.project,Fin.append_right,clock] at h
    exact (fixed j).trans h
  have admitted : x ∘ p.free ∈ E.field.core.freeDomain := by
    rw [oldEq]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2
  apply access x ?_ ?_ admitted
  · apply inside (fun j => x (Fin.cast hk j))
    · intro i l eq
      have index : Fin.cast hk (g.free i) = p.free l := Fin.ext (retained l i eq.symm).symm
      change x (Fin.cast hk (g.free i)) = _
      rw [index]
      exact congrFun oldEq l
    · intro j fresh
      let i := Fin.cast hk j
      have fresh' : i ∉ range p.free := by
        rintro ⟨l,eq⟩
        let l' : Fin E.first.k := Fin.cast E.first_k.symm l
        have same : g.free l' = j := Fin.ext ((retained l l' rfl).symm.trans (congrArg Fin.val eq))
        exact fresh ⟨l',same⟩
      have ref := (kept a).2.2 i j rfl fresh'
      change |x i - J.field.freeInput (J.anchors.point (u (w a))) j| <
        c * r (J.index (u (w a))) ^ pw
      have index := (kept a).1
      simp only [Function.comp_apply] at ref index
      rw [← ref,← index]
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist x (D.field.freeInput (D.anchors.point a)) i).trans_lt near
  · intro j
    change |x j - D.field.freeInput (D.anchors.point a) j| ≤ 1
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x (D.field.freeInput (D.anchors.point a)) j).trans (near.le.trans small.le)

namespace StageChain

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k ↪o Fin K}

/-- The initial free room used by the tube induction is the room of
the actual first chart, including its unchanged flag signature. -/
theorem initialFreeDomain_heq (H : StageChain source free Y B) :
    HEq H.initialFreeDomain H.endpoint.first.field.core.freeDomain := by
  have transfer {X Z : Endpoint source} {r : ℕ} {U : Set (Space r)}
      (eq : Z.first = X.first) (h : HEq U X.first.field.core.freeDomain) :
      HEq U Z.first.field.core.freeDomain := by rw [eq]; exact h
  induction H with
  | start O h => rfl
  | absorb H ready f adm ok pos can ih =>
    exact transfer (first_append (E := H.endpoint) (D := (H.absorb ready f adm ok pos can).endpoint) rfl) ih
  | move H M ok points ih =>
    exact transfer (first_append (E := H.endpoint) (D := (H.move M ok points).endpoint) rfl) ih
  | implicit H idx ready reg ok s strict along ih =>
    exact transfer (first_append (E := H.endpoint) (D := (H.implicit idx ready reg ok s strict along).endpoint) rfl) ih
  | adjust H offset small fixed ok ih =>
    exact transfer (first_append (E := H.endpoint) (D := (H.adjust offset small fixed ok).endpoint) rfl) ih
  | narrow H U W cut inside ih =>
    exact transfer (first_append (E := H.endpoint) (D := (H.narrow U W cut inside).endpoint) rfl) ih
  | subsequence H s strict ih =>
    exact transfer (first_append (E := H.endpoint) (D := (H.subsequence s strict).endpoint) rfl) ih

private theorem freeRoom_transport {a b : ℕ} (e : b = a)
    {U : Set (Space a)} {V : Set (Space b)} (same : HEq U V) :
    U = (fun x : Space a => fun j : Fin b => x (Fin.cast e j)) ⁻¹' V := by
  subst b
  obtain rfl := eq_of_heq same
  ext x
  rfl

/-- The complete room clause for a matched history follows from its
primitive room on the common clock and the actual preimage cuts. -/
theorem addedPowerRoom_of_matched (H : StageChain source free Y B)
    {p : Retention E H.endpoint} {g : Retention E.first J}
    {u v w anchors : ℕ → ℕ} {r : ℕ → ℝ}
    (first : H.endpoint.first = J) (insertion : p.sameInsertion g)
    (matchClock : ∀ a, J.index (u a) = E.index (v a))
    (hw : StrictMono w) (same : p.SameStage anchors) (kept : p.KeepsAddedAt J (u ∘ w))
    (limit : Tendsto r atTop (𝓝 0)) (pos : ∀ a, 0 < r a) (initial : AddedRoomAlong E J g u v r)
    (cuts : H.cutsAdmit (fun x : Space K => x ∘ p.free ∈ E.field.core.freeDomain)) : p.AddedPowerRoom r := by
  have hk : J.k = H.endpoint.k := by rw [← first]; exact H.endpoint.first_k
  have h := H.initialFreeDomain_heq
  rw [first] at h
  have eq := freeRoom_transport hk h
  have preserved := H.tubeKept _ cuts
  rw [eq] at preserved
  exact p.addedPowerRoom_of_tube hk insertion.2.1.symm matchClock hw same kept limit pos initial preserved

end StageChain

/-- It suffices to supply the primitive chronological retest on the
common clock, choosing every explicit cut to admit the retained free
inputs. The power room of that retest is then a theorem of its history. -/
theorem retestAlong_of_history (g : Retention E.first J)
    (replay : ∀ (s u v : ℕ → ℕ), g.Primitive s → StrictMono u → StrictMono v →
      (∀ a, J.index (u a) = E.index (v a)) → FloorPlan.correctedAt (V := E) g v u →
      ∀ r : ℕ → ℝ, (∀ a, 0 < r a) → Tendsto r atTop (𝓝 0) → AddedRoomAlong E J g u v r →
        g.PrimitiveRetestReceipt ∧ Reached source fun D => D.first = J ∧
          ∃ (p : Retention E D) (anchors w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧
            p.chronological anchors ∧ p.KeepsAddedAt J (u ∘ w) ∧
            D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    RetestAlong E J g := by
  intro s u v prim hu hv clock corrected r pos limit initial
  obtain ⟨receipt,out⟩ := replay s u v prim hu hv clock corrected r pos limit initial
  refine ⟨receipt,?_⟩
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,anchors,w,hw,ins,chron,keep,cuts⟩ := out
  exact H.endpoint.reached _ ⟨first,p,anchors,w,hw,ins,chron,keep,
    H.chain.addedPowerRoom_of_matched first ins clock hw chron.1 keep limit pos initial cuts⟩

#print axioms StageChain.initialFreeDomain_heq
#print axioms StageChain.addedPowerRoom_of_matched
#print axioms retestAlong_of_history

#print axioms Retention.narrow_rooms_exact
#print axioms Retention.narrow_tube
#print axioms Retention.addedPowerRoom_of_tube

end Hilbert16.CleanRoom
