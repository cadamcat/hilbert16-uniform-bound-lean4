import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedHits
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.FrontExtendValid
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.PromotionChargeAppend
import Hilbert16.CleanRoom.Tools.PromotionCutProfile
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RecipeStartCompose
import Hilbert16.CleanRoom.Tools.ResponseCutLayout
import Hilbert16.CleanRoom.Tools.ResponseOnCut
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SectionResponse
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectionsVisible
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
/-! # The visible response seen from the section of the parent

A visible response on a closed start, seen from the section of the ambient
parent, is again a visible response. Its first changes are the selections and
cuts after the section; they carry no shape, no charge and no restriction, and
they keep every input in place. The base of the response is reached from the
ambient section by selections, which form a visible prefix; the scalar is read
on the base through these selections.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:59–98,233–262,383–401,627–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A selection or a product cut as a change is a selection or a product cut. -/
theorem Instruction.frontChange_cases {m' k' : ℕ} (i : Instruction) :
    i.frontChange m' k' = .select ∨
      ∃ (l : ℕ) (U : Set (Space l)) (W : Set (Space k')), i.frontChange m' k' = .narrow U W := by
  unfold Instruction.frontChange
  split
  · split
    · exact Or.inr ⟨_, _, _, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem Instruction.frontChange_shape {m' k' : ℕ} (i : Instruction) : (i.frontChange m' k').shape = none := by
  rcases i.frontChange_cases (m' := m') (k' := k') with h | ⟨l, U, W, h⟩ <;> rw [h] <;> rfl

theorem Instruction.frontChange_structural {m' k' : ℕ} (i : Instruction) : (i.frontChange m' k').Structural := by
  rcases i.frontChange_cases (m' := m') (k' := k') with h | ⟨l, U, W, h⟩ <;> rw [h] <;> trivial

theorem Instruction.frontChange_not_restrict {m' k' : ℕ} (i : Instruction) (l : ℕ) :
    i.frontChange m' k' ≠ .restrict l := by
  rcases i.frontChange_cases (m' := m') (k' := k') with h | ⟨l', U, W, h⟩ <;> rw [h] <;> intro e <;> cases e

/-- Selections and product cuts carry no charge. -/
theorem Factors.inventory_front {m' k' : ℕ} (F' : FlagSignature m' k') :
    ∀ (ps rest : List Instruction), Factors.inventory F' ps (rest.map (Instruction.frontChange m' k')) = []
  | _, [] => rfl
  | ps, i :: rest => by
    simp only [List.map_cons, Factors.inventory]
    rw [Factors.inventory_front F' _ rest, List.append_nil]
    rcases i.frontChange_cases (m' := m') (k' := k') with h | ⟨l, U, W, h⟩ <;> rw [h] <;> rfl

theorem front_shapes {m' k' : ℕ} (rest : List Instruction) :
    (rest.map (Instruction.frontChange m' k')).filterMap Change.shape = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact i.frontChange_shape

/-- Selections and product cuts keep every input in its place. -/
theorem front_preserves {m' k' : ℕ} (rest : List Instruction) (x : InputPlace) :
    Change.preserves (rest.map (Instruction.frontChange m' k')) x x := by
  unfold Change.preserves
  rw [front_shapes]
  exact rfl

private theorem emb_val {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {f : Fin a ↪o Fin b}
    {g : Fin a' ↪o Fin b'} (h : HEq g f) (x : Fin a) (x' : Fin a') (hx : x.val = x'.val) :
    (f x).val = (g x').val := by
  subst ha hb
  obtain rfl := eq_of_heq h
  obtain rfl : x = x' := Fin.ext hx
  rfl

private theorem range_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {f : Fin a ↪o Fin b}
    {g : Fin a' ↪o Fin b'} (h : HEq g f) (y : Fin b) (y' : Fin b') (hy : HEq y y')
    (mem : y' ∈ range g) : y ∈ range f := by
  subst ha hb
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq hy
  exact mem

private theorem fin_heq {a a' : ℕ} (ha : a = a') (x : Fin a) (x' : Fin a') (hx : HEq x x') : x.val = x'.val := by
  subst ha
  obtain rfl := eq_of_heq hx
  rfl

private theorem ofIndex_eq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (x : Fin (a+b)) (x' : Fin (a'+b'))
    (hx : x.val = x'.val) : InputPlace.ofIndex x = InputPlace.ofIndex x' := by
  subst ha hb
  obtain rfl : x = x' := Fin.ext hx
  rfl

private theorem cast_store_ordinary {M K M' K' d l : ℕ} (hm : M = M') (hk : K = K') (z : Fin l) :
    Change.cast hm hk (.store (.ordinary z : PacketFormula d l M K)) =
      .store (.ordinary z : PacketFormula d l M' K') := by
  subst hm hk
  rfl

private theorem inventory_cast {M K M' K' : ℕ} (hm : M = M') (hk : K = K') {F : FlagSignature M K}
    {F' : FlagSignature M' K'} (hF : HEq F F') (ps : List Instruction) (cs : List (Change M K)) :
    Factors.inventory F' ps (cs.map (Change.cast hm hk)) =
      (Factors.inventory F ps cs).map (fun γ => γ ∘ Fin.cast hm.symm) := by
  subst hm hk
  obtain rfl := eq_of_heq hF
  have eq : Change.cast (rfl : M = M) (rfl : K = K) = id := funext fun _ => rfl
  have eq' : (fun γ : Space M => γ ∘ Fin.cast (rfl : M = M)) = id := funext fun _ => rfl
  rw [eq, List.map_id, eq', List.map_id]

private theorem signature_heq {X Y : Σ m k : ℕ, FlagSignature m k} (h : X = Y) : HEq X.2.2 Y.2.2 := by
  cases h
  rfl

namespace Endpoint.Earlier

/-- Selections keep the ordinary inputs and the scalar names. -/
theorem select_only_dims {U V : Endpoint source} (h : U.Earlier V) (tail : List Instruction)
    (steps : V.instructions = U.instructions ++ tail) (all : ∀ i ∈ tail, i = .select) :
    V.n = U.n ∧ V.d = U.d := by
  obtain ⟨B', H, eq, _, _, _⟩ := h.select_only_receipt tail steps all
  subst eq
  exact ⟨rfl, rfl⟩

end Endpoint.Earlier

namespace Endpoint

private theorem front_at {I K : Endpoint source} {rest : List Instruction}
    (e : I.instructions = K.instructions ++ rest) (f : ∀ i ∈ rest, i.Front) (j : ℕ)
    (hj : K.instructions.length ≤ j) (i : Instruction) (hi : I.instructions[j]? = some i) : i.Front := by
  rw [e, List.getElem?_append_right hj] at hi
  exact f i (List.mem_of_getElem? hi)

private theorem restrict_at {I K U : Endpoint source} {rest : List Instruction} (s : SectionOf U K)
    (e : I.instructions = K.instructions ++ rest) :
    I.instructions[K.instructions.length - 1]? = some (.restrict K.n) ∧ 0 < K.instructions.length := by
  have hk := s.2.2.2.2
  have len : K.instructions.length = U.instructions.length + 1 := by rw [hk]; simp
  refine ⟨?_, by omega⟩
  rw [e, List.getElem?_append_left (by omega), show K.instructions.length - 1 = U.instructions.length by omega,
    hk]
  simp

/-- The section after which a calculation makes only selections and cuts is
unique. -/
theorem front_section_unique {I K₁ K₂ U₁ U₂ : Endpoint source} (h₁ : K₁.Earlier I) (h₂ : K₂.Earlier I)
    (s₁ : SectionOf U₁ K₁) (s₂ : SectionOf U₂ K₂) {rest₁ rest₂ : List Instruction}
    (e₁ : I.instructions = K₁.instructions ++ rest₁) (e₂ : I.instructions = K₂.instructions ++ rest₂)
    (f₁ : ∀ i ∈ rest₁, i.Front) (f₂ : ∀ i ∈ rest₂, i.Front) : K₁ = K₂ := by
  have len : K₁.instructions.length = K₂.instructions.length := by
    obtain ⟨r₁, p₁⟩ := restrict_at s₁ e₁
    obtain ⟨r₂, p₂⟩ := restrict_at s₂ e₂
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact front_at e₁ f₁ _ (by omega) _ r₂
    · exact front_at e₂ f₂ _ (by omega) _ r₁
  have l₁ : K₁.instructions.length = K₁.path.length := by simp [Endpoint.instructions]
  have l₂ : K₂.instructions.length = K₂.path.length := by simp [Endpoint.instructions]
  rw [← h₁.atStep_length, ← h₂.atStep_length]
  congr 1
  omega

end Endpoint

namespace Retention

/-- Two passive comparisons with the same insertion and the same dimensions put
every input at the same position. -/
theorem position_val_of_sameInsertion {E D U V : Endpoint source} (p : Retention E D) (g : Retention U V)
    (pp : p.Passive) (ins : p.sameInsertion g) (hn : E.n = U.n) (hn' : D.n = V.n) (hk : E.k = U.k)
    (hk' : D.k = V.k) (i : Fin (E.n+E.k)) (i' : Fin (U.n+U.k)) (hi : i.val = i'.val) :
    (p.position i).val = (g.position i').val := by
  induction i using Fin.addCases with
  | left x =>
    induction i' using Fin.addCases with
    | left x' =>
      simp only [Retention.position, Fin.addCases_left, Fin.val_castAdd] at hi ⊢
      rw [pp.1 x, ins.2.2.1.1 x', ins.2.2.2]
      omega
    | right x' =>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hi
      have := x.isLt
      omega
  | right x =>
    induction i' using Fin.addCases with
    | left x' =>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hi
      have := x'.isLt
      omega
    | right x' =>
      simp only [Retention.position, Fin.addCases_right, Fin.val_natAdd] at hi ⊢
      rw [hn', emb_val hk hk' ins.2.1 x x' (by omega)]

end Retention

namespace Segment

variable {W J Z I E D K : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- A front of selections and cuts carries no charge; the charges of the later
calculation are read on the earlier chart. Source: `05-elimination.tex:69–83,233–245`. -/
theorem front_extend_charges (C : Segment J K I) (S : Segment Z I D) (rest : List Instruction)
    (changes : C.changes = rest.map (Instruction.frontChange K.m K.k)) (τ η : ℕ → ℝ)
    (charged : S.chargesAtHits τ) (width : ∀ a, S.hitScale τ a = (C.extend S.suffix).hitScale η a) :
    (C.extend S.suffix).chargesAtHits η := by
  intro γ mem
  change γ ∈ Factors.inventory K.F K.instructions (C.extend S.suffix).changes at mem
  rw [Segment.extend_changes, Factors.inventory_concat, C.expands, changes, Factors.inventory_front,
    List.nil_append] at mem
  have hF : HEq I.F K.F := (signature_heq (Endpoint.Earlier.frame_eq C.earlier)).symm
  rw [inventory_cast C.sameFlag.symm C.sameFree.symm hF] at mem
  obtain ⟨γ', mem', rfl⟩ := List.mem_map.mp mem
  have old := charged γ' mem'
  rw [show S.hitScale τ = (C.extend S.suffix).hitScale η from funext width] at old
  exact C.earlier.pull_moderate C.sameFlag.symm S.earlier old

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The visible response seen from the section of the parent: the selections and
cuts after the section, followed by the response read on a selected common
product cut, form a visible response on the ambient section, for the scalar read
through the selections after the ambient section.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:59–98,233–262,383–401,627–659`. -/
theorem section_response_visible (calculus : Packages.FormulaPacketClosure source)
    (S : Segment Z I E) {r₀ : ℕ} {L : Layout S 0 r₀} (j : Fin (Z.d+1)) (resp : S.VisibleResponse j L)
    (positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0) (small : Tendsto (Z.samples j) atTop (𝓝 0))
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K) (r : Retention J K) (rest : List Instruction)
      (C : Segment J K I) (B : Segment J J Z) (R : ExactReplayCut B C S)
      (i : Fin (J.d+1)) (r' : ℕ) (M : Layout (C.extend (S.extend R.tail).suffix) 0 r')
      (resp' : (C.extend (S.extend R.tail).suffix).VisibleResponse i M),
      q.Closed t ∧ r.Closed t ∧ S.retention.sameInsertion q ∧ q.sameInsertion r ∧ W.d = U.d ∧ J.d = K.d ∧
      (∀ᶠ a in atTop, r.project (K.anchors.point a) = J.anchors.point (t a)) ∧
      I.instructions = K.instructions ++ rest ∧ (∀ i ∈ rest, i.Front) ∧
      C.retention = r ∧ C.clock = t ∧ C.changes = rest.map (Instruction.frontChange K.m K.k) ∧
      B.Plain ∧ B.changes = tail.map (fun _ => .select) ∧ i.val = j.val ∧
      ((C.extend (S.extend R.tail).suffix).outputSlot i resp'.regular.1.slots).val =
        (S.outputSlot j resp.regular.1.slots).val ∧
      (∀ x ∈ R.D.field.core.realDomain,
        (C.extend (S.extend R.tail).suffix).input x = B.input ((S.extend R.tail).input x)) ∧
      (C.extend (S.extend R.tail).suffix).index = B.index ∘ (S.extend R.tail).index ∧
      (∃ N : ℕ, ∀ a, R.selector a = a + N) ∧
      ∃ L₁ : Layout (S.extend R.tail) 0 r₀, L₁.Regular := by
  obtain ⟨U,K,before,q,t,sec,r,rest,C,B,R,ε,qcl,rcl,qins,rins,hWU,hJK,rhits,restSteps,restFront,
    Cret,Cclock,Cchanges,Bplain,Bchanges,hε,near,shift⟩ :=
    S.closed_section_response resp.regular.1 resp.recipe resp.quiet sect pick tail steps only
  -- dimensions
  obtain ⟨dZn, dZd⟩ := pick.select_only_dims tail steps only
  have dZI : Z.d = I.d := resp.recipe.count resp.quiet
  have rins' : S.retention.sameInsertion r := Retention.sameInsertion_trans qins rins
  have leJK : J.n ≤ K.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding r.ordinary
  have leZI : Z.n ≤ I.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.retention.ordinary
  have dKI : I.n = K.n := by have := rins'.2.2.2; omega
  have fm : K.m = I.m := C.sameFlag
  have fk : K.k = I.k := C.sameFree
  have gm : J.m = Z.m := B.sameFlag
  have gk : J.k = Z.k := B.sameFree
  -- the slot on the ambient section and the plain prefix of the selections
  let i : Fin (J.d+1) := ⟨j.val, by have := j.isLt; omega⟩
  have selects : ∀ c ∈ B.changes, c = .select := by
    intro c hc
    rw [Bchanges] at hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    rfl
  have hitsB : B.Hits := InductionCases.selections_hits B Bplain selects
  have slotB : ∀ h : J.d ≤ Z.d, B.outputSlot i h = j := fun h => Fin.ext (Bplain.outputSlot_val i h)
  have positiveB : ∀ᶠ a in atTop, J.samples i (B.index a) ≠ 0 := by
    filter_upwards [positive] with a ha
    rwa [← InductionCases.Segment.samples_hit B hitsB i a, slotB]
  have smallB : Tendsto (fun a => J.samples i (B.index a)) atTop (𝓝 0) := by
    refine small.congr fun a => ?_
    rw [← InductionCases.Segment.samples_hit B hitsB i a, slotB]
  obtain ⟨dim, ready⟩ := InductionCases.selections_visible calculus B Bplain selects i positiveB smallB
  have resp₁ : S.VisibleResponse (B.outputSlot i ready.regular.1.slots) L := by
    rw [slotB]
    exact resp
  -- the response on the cut
  have hitsC := ready.regular.1
  have hitsS := resp₁.regular.1
  obtain ⟨Q,controlS⟩ := resp₁.control 0
  have unitsS : ∀ᶠ a in atTop,
      0 < S.hitScale (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|) a ∧
      S.hitScale (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|) a ≤ 1 := by
    filter_upwards [hitsS.strict.tendsto_atTop.eventually positive] with a ha
    change 0 < min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.index a)| ∧
      min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.index a)| ≤ 1
    rw [slotB]
    exact ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩
  have boundsS := controlS.2.2.2.2
  have roomS := L.cut_room boundsS (Eventually.of_forall (L.assemble_anchor hitsS)) unitsS le_rfl
  have jacS : L.JacobianBound id L.anchor
      (S.hitScale (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|))
      (Q.powers Q.shape.length).inverseJacobian := by
    obtain ⟨_,_,_,K₀,_,_,_,hK₀,nearK⟩ := boundsS
    exact ⟨K₀,hK₀,nearK.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  obtain ⟨L'',ok'',stores'',_,jac'',room''⟩ :=
    R.layout_room_added L resp₁.regular resp₁.stores _ _ _ ε hε near unitsS roomS jacS
  have scaleCut := R.extended_hitScale
    (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|)
  rw [← scaleCut] at jac'' room''
  have unitsS' : ∀ᶠ a in atTop,
      0 < (S.extend R.tail).hitScale
        (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|) a ∧
      (S.extend R.tail).hitScale
        (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|) a ≤ 1 := by
    rw [scaleCut]
    exact R.strict.tendsto_atTop.eventually unitsS
  have keeps'' := R.extended_keepsRoom resp₁.room hε near unitsS'
  have hitsS' : (S.extend R.tail).Hits := ok''.1
  have le : E.d ≤ R.D.d := R.tail.earlier.d_le
  have slotCut : ∀ x : Fin (Z.d+1), (S.extend R.tail).outputSlot x ok''.1.slots =
      S.outputSlot x resp.regular.1.slots := by
    intro x
    exact Fin.ext ((congrArg Fin.val (Segment.extend_outputSlot_of_plain S R.tail R.plain
      x resp.regular.1.slots le ok''.1.slots)).trans
      (R.plain.outputSlot_val (S.outputSlot x resp.regular.1.slots) le))
  have unitEnd : R.D.UnitAt ((S.extend R.tail).outputSlot (B.outputSlot i hitsC.slots) ok''.1.slots) := by
    have moved := E.selectedCut_unit calculus R.strict R.cut R.points _ resp₁.unit
    rw [slotCut]
    exact moved
  -- the composed calculation
  have ret : C.retention = B.retention.compose r := by
    rw [Cret, Bplain.1, Retention.identity_compose]
  obtain ⟨nodes,frees⟩ := composed_nodes_frees_of B (S.extend R.tail) r rins'
    (C.extend (S.extend R.tail).suffix) ret
  have slots : S.retention.SlotsAlong r := by
    intro x
    refine ⟨⟨x.val, by have := x.isLt; omega⟩, rfl, ?_⟩
    rw [S.retention.slot_eq_cast dZI, r.slot_eq_cast hJK]
    simp only [Fin.val_cast]
  have names : ∀ (x : Fin (J.d+1)) (h : J.d ≤ R.D.d),
      ((C.extend (S.extend R.tail).suffix).outputSlot x h).val =
        ((S.extend R.tail).outputSlot (B.outputSlot x hitsC.slots) hitsS'.slots).val :=
    fun x h => Retention.SlotsAlong.composed_outputSlot_val B C (S.extend R.tail) r ret slots x h
      hitsC.slots hitsS'.slots
  have map : ∀ x ∈ R.D.field.core.realDomain,
      (C.extend (S.extend R.tail).suffix).input x = B.input ((S.extend R.tail).input x) := by
    intro x hx
    rw [Segment.extend_input]
    exact R.input_eq x hx
  have clock : (C.extend (S.extend R.tail).suffix).index = B.index ∘ (S.extend R.tail).index := R.clock_eq
  have hitsW : (C.extend (S.extend R.tail).suffix).Hits :=
    Segment.Hits.of_composed B hitsC (S.extend R.tail) hitsS' _ map clock nodes frees names
  -- admission
  have front : ∀ c ∈ C.changes, c.shape = none := by
    intro c hc
    rw [Cchanges] at hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact x.frontChange_shape
  have firstC : ∀ l c, C.changes[l]? = some c → C.validChange l c := by
    intro l c hc
    apply C.validChange_of_structural l c
    have mem := List.mem_of_getElem? hc
    rw [Cchanges] at mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact x.frontChange_structural
  have position : ∀ (y : Fin (Z.n+Z.k)) (y' : Fin (J.n+J.k)), y.val = y'.val →
      (S.retention.position y).val = (r.position y').val :=
    Retention.position_val_of_sameInsertion S.retention r resp.recipe.passive rins' dZn dKI gk.symm fk.symm
  have added : ∀ x ∉ range (S.extend R.tail).retention.position, ∃ l ∉ range C.retention.position,
      Change.preserves C.changes (InputPlace.ofIndex l) (InputPlace.ofIndex x) := by
    intro x fresh
    let l : Fin (K.n+K.k) := ⟨x.val, by have := x.isLt; omega⟩
    refine ⟨l, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      apply fresh
      refine ⟨⟨y.val, by have := y.isLt; omega⟩, Fin.ext ?_⟩
      rw [Cret] at hy
      exact (position ⟨y.val, by have := y.isLt; omega⟩ y rfl).trans (congrArg Fin.val hy)
    · rw [ofIndex_eq dKI.symm fk l x rfl, Cchanges]
      exact front_preserves rest _
  have nodesV : ∀ (a : Fin I.m) (a' : Fin K.m), HEq a a' → a' ∈ range C.retention.node →
      a ∈ range (S.extend R.tail).retention.node := by
    intro a a' ha mem
    rw [Cret] at mem
    exact range_heq gm.symm fm.symm rins'.1 a a' ha mem
  have freesV : ∀ (a : Fin I.k) (a' : Fin K.k), HEq a a' → a' ∈ range C.retention.free →
      a ∈ range (S.extend R.tail).retention.free := by
    intro a a' ha mem
    rw [Cret] at mem
    exact range_heq gk.symm fk.symm rins'.2.1 a a' ha mem
  have validW := Segment.extend_valid_front C (S.extend R.tail) front firstC ok''.2.2.1 added nodesV freesV
  -- the start, the quiet stores and the restrictions
  have recipeW : (C.extend (S.extend R.tail).suffix).retention.Closed
      (C.extend (S.extend R.tail).suffix).clock := by
    change C.retention.Closed C.clock
    rw [Cret, Cclock]
    exact rcl
  have quietW : (C.extend (S.extend R.tail).suffix).retention.NoQuietStores := by
    change C.retention.NoQuietStores
    rw [Cret]
    exact r.noQuietStores_of_count hJK
  have wholeC : C.noRestriction := by
    intro l mem
    rw [Cchanges] at mem
    obtain ⟨x, _, h⟩ := List.mem_map.mp mem
    exact x.frontChange_not_restrict l h
  have wholeW : (C.extend (S.extend R.tail).suffix).noRestriction := by
    apply Segment.extend_no_restriction
    · exact wholeC
    · exact ok''.2.1
  -- the stored records
  have storesW : (C.extend (S.extend R.tail).suffix).StoresRecords := by
    intro x fresh
    let x' : Fin I.n := ⟨x.val, by have := x.isLt; omega⟩
    have fresh' : Fin.castAdd I.k x' ∉ range (S.extend R.tail).retention.position := by
      rintro ⟨y, hy⟩
      apply fresh
      refine ⟨⟨y.val, by have := y.isLt; omega⟩, Fin.ext ?_⟩
      have e := position y ⟨y.val, by have := y.isLt; omega⟩ rfl
      have hy' := congrArg Fin.val hy
      change (C.retention.position _).val = _
      rw [Cret]
      exact e.symm.trans hy'
    obtain ⟨t', d, l, z, at_t, keep⟩ := stores'' x' fresh'
    refine ⟨C.changes.length + t', d, l, z, ?_, ?_⟩
    · rw [C.extend_getElem?_tail (S.extend R.tail).suffix t']
      have at_t' : (S.extend R.tail).suffix.changes[t']? =
          some (.store (.ordinary z : PacketFormula d l I.m I.k)) := at_t
      rw [at_t']
      exact congrArg some (cast_store_ordinary C.sameFlag.symm C.sameFree.symm z)
    · rw [Segment.extend_changes, List.take_length_add_append, ← List.map_take]
      apply Change.preserves_append _ _ _ ((Change.preserves_cast _ _ _ _ _).mpr keep)
      rw [Cchanges]
      exact front_preserves rest _
  -- the count of the added inputs
  have promC : C.promotionCount = 0 := by
    unfold Segment.promotionCount
    rw [Cchanges, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    rcases x.frontChange_cases (m' := K.m) (k' := K.k) with h | ⟨l', U', W', h⟩ <;> rw [h] <;> simp
  have countW : (C.extend (S.extend R.tail).suffix).retention.addedCount =
      (C.extend (S.extend R.tail).suffix).promotionCount := by
    have h₁ : S.retention.addedCount = r₀ + 0 := L''.addedCount_eq
    have h₂ := ok''.count
    have h₃ := Retention.addedCount_size r
    have h₄ := Retention.addedCount_size S.retention
    have h₅ := Segment.extend_promotion_count C (S.extend R.tail).suffix
    have same : (S.extend R.tail).suffix.promotionCount = (S.extend R.tail).promotionCount := rfl
    change C.retention.addedCount = _
    rw [Cret]
    omega
  -- the charges
  have posS : ∀ᶠ a in atTop,
      0 ≤ S.hitScale (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|) a :=
    Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
  have chargesS' := Segment.charges_after_reading_cut S R.strict R.cut R.points _ (controlS.chargesAtHits posS)
  have widthS : ∀ a,
      (S.extend R.tail).hitScale (fun a => min 1 |Z.samples (B.outputSlot i ready.regular.1.slots) (S.clock a)|) a =
        (C.extend (S.extend R.tail).suffix).hitScale
          (fun a => min 1 |J.samples i ((C.extend (S.extend R.tail).suffix).clock a)|) a := by
    intro a
    change min 1 |Z.samples (B.outputSlot i hitsC.slots) ((S.extend R.tail).index a)| =
      min 1 |J.samples i ((C.extend (S.extend R.tail).suffix).index a)|
    rw [InductionCases.Segment.samples_hit B hitsC i, clock]
    rfl
  have chargesW := front_extend_charges C (S.extend R.tail) rest Cchanges _ _ chargesS' widthS
  -- the scalar along the composed hits
  have positiveW : ∀ᶠ a in atTop, J.samples i ((C.extend (S.extend R.tail).suffix).index a) ≠ 0 := by
    rw [clock]
    exact hitsS'.strict.tendsto_atTop.eventually positiveB
  have smallW : Tendsto (fun a => J.samples i ((C.extend (S.extend R.tail).suffix).index a)) atTop (𝓝 0) := by
    rw [clock]
    exact smallB.comp hitsS'.strict.tendsto_atTop
  obtain ⟨r'',M',pre⟩ := visiblePrefix_of_composed_parts_along calculus i ready L'' ok'' jac'' room'' keeps''
    _ hitsW map clock frees validW recipeW quietW wholeW storesW countW chargesW positiveW smallW
  have sameSlot : (C.extend (S.extend R.tail).suffix).outputSlot i pre.regular.1.slots =
      (S.extend R.tail).outputSlot (B.outputSlot i hitsC.slots) ok''.1.slots := Fin.ext (names i _)
  have unitW : R.D.UnitAt ((C.extend (S.extend R.tail).suffix).outputSlot i pre.regular.1.slots) := by
    rw [sameSlot]
    exact unitEnd
  refine ⟨U,K,before,q,t,sec,r,rest,C,B,R,i,r'',M',{ toVisiblePrefix := pre, unit := unitW },
    qcl,rcl,qins,rins,hWU,hJK,rhits,restSteps,restFront,Cret,Cclock,Cchanges,Bplain,Bchanges,rfl,?_,map,clock,
    shift,L'',ok''⟩
  change ((C.extend (S.extend R.tail).suffix).outputSlot i pre.regular.1.slots).val = _
  rw [sameSlot, slotCut, slotB]

#print axioms Instruction.frontChange_cases
#print axioms Factors.inventory_front
#print axioms front_preserves
#print axioms Endpoint.Earlier.select_only_dims
#print axioms Retention.position_val_of_sameInsertion
#print axioms Endpoint.front_section_unique
#print axioms front_extend_charges
#print axioms section_response_visible

end Segment

end Hilbert16.CleanRoom
