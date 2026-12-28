import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayRoom
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestMoveOrdinaryMap
import Hilbert16.CleanRoom.Transport
/-! # The added inputs pass unchanged through a replayed continuation

The input map of every replaying operation keeps the free inputs and the
first block of ordinary inputs; for an interchange this is the retained
part of the affine map, which fixes the added coordinates. Hence the
added inputs of the replaying chart are read unchanged at its end.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–239,604–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The input of a move keeps a first-block coordinate, provided an
interchange fixes it. -/
theorem Move.input_first {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c) {e : ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), M.instruction = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (x : Space (l + k)) (j : Fin n) (i : Fin l) (hij : i.val = j.val) (small : j.val < e) :
    M.input k x (Fin.castAdd k j) = x (Fin.castAdd k i) := by
  cases M with
  | affine b c L =>
    obtain ⟨eq,linear⟩ := fixes b c L rfl j small
    rw [Move.input_ordinary_at]
    have same : i = j := Fin.ext hij
    subst same
    change affineOrdinaryMap b c L (packetOrdinaryInput x) i = x (Fin.castAdd k i)
    simp only [affineOrdinaryMap,Pi.add_apply,Pi.sub_apply,eq,linear,sub_self,zero_add]
    rfl
  | passive b r z hz =>
    change coordinateSelector (passiveInputIndex _ _ k) x (Fin.castAdd k j) = _
    rw [coordinateSelector_apply,passiveInputIndex,Fin.addCases_left]
    exact congrArg x (Fin.ext (by simp [hij]))
  | «section» =>
    have same : j = i.castSucc := Fin.ext (by simp [hij])
    subst same
    simp only [Move.input, Move.insert, Fin.append_left, Fin.snoc_castSucc]

/-- An actual operation keeps the first-block ordinary inputs that an
interchange fixes. -/
theorem ActualStep.firstInputs {U V : Endpoint source} {j : Instruction} (act : ActualStep U V j) {e : ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), j = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (h : U.Earlier V) (x : Space (V.n+V.k)) (l : Fin U.n) (i : Fin V.n) (hil : i.val = l.val)
    (small : l.val < e) :
    U.inputAt V h x (Fin.castAdd U.k l) = x (Fin.castAdd V.k i) := by
  cases act with
  | absorb U f adm ok pos can =>
    have input : U.inputAt (U.history.absorb f adm ok pos can).endpoint h = id :=
      U.history.absorb_inputAt f adm ok pos can h
    rw [input]
    exact congrArg x (Fin.ext (by simp [hil]))
  | move U M ok points =>
    have input : U.inputAt (U.afterMove M ok points) h = M.input U.k := U.history.move_inputAt M ok points h
    rw [input]
    exact M.input_first fixes x l i hil small
  | solve H idx reg ok s strict along =>
    have input := H.implicit_inputAt idx reg ok s strict along h
    rw [input]
    have same : l = Fin.castAdd _ i := Fin.ext (by simp [hil])
    subst same
    change Fin.append (Fin.append (packetOrdinaryInput x) _) (packetFreeInput x)
      (Fin.castAdd _ (Fin.castAdd _ i)) = _
    rw [Fin.append_left,Fin.append_left]
    rfl
  | adjust U offset small' fixed ok =>
    have path : (U.adjustCoordinates offset small' fixed ok).path = Position.append U U.path .adjust id id := by
      cases U
      rfl
    have input : U.inputAt (U.adjustCoordinates offset small' fixed ok) h = id :=
      (Endpoint.at_last_step path).choose_spec.1
    rw [input]
    exact congrArg x (Fin.ext (by simp [hil]))
  | narrow _ O S cut points =>
    have path : (U.narrowTo O S cut points).path = Position.append U U.path (.narrow O S) id id := by
      cases U
      rfl
    have input : U.inputAt (U.narrowTo O S cut points) h = id := (Endpoint.at_last_step path).choose_spec.1
    rw [input]
    exact congrArg x (Fin.ext (by simp [hil]))
  | select U s grows =>
    have input : U.inputAt (U.selectAnchors s grows) h = id := U.history.subsequence_inputAt s grows h
    rw [input]
    exact congrArg x (Fin.ext (by simp [hil]))

/-- The interchange of a replaying operation fixes the added ordinary
coordinates. -/
theorem Retention.StepRecord.fixes {E D E' V : Endpoint source} {p : Retention E D}
    {q : Retention E' V} {i j : Instruction} (record : p.StepRecord q i j) (pass : p.Passive) :
    ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), j = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < D.n - E.n → b' j' = c' j' ∧ ∀ x, L' x j' = x j' := by
  intro N b' c' L' hj j' small
  rcases record.1 with ⟨_,_,bad⟩ | ⟨c,L,c'',L'',_,hj',ret⟩ | ⟨_,_,_,bad⟩ |
    ⟨_,_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,bad,_,_⟩ | ⟨_,bad⟩ | ⟨_,bad⟩
  all_goals try (rw [hj] at bad; cases bad)
  obtain ⟨hN,hb,hc,hL⟩ := Instruction.affine.inj (hj.symm.trans hj')
  subst hN
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hL
  have outside : j' ∉ range p.ordinary := (pass.ordinary_not_range j').mpr small
  exact ret.2.2 j' outside

/-- The replaying operation of a record keeps the added ordinary inputs. -/
theorem Retention.StepRecord.firstInputs {E D E' V : Endpoint source} {p : Retention E D}
    {q : Retention E' V} {i j : Instruction} (record : p.StepRecord q i j) (pass : p.Passive)
    (h : D.Earlier V) (x : Space (V.n+V.k)) (l : Fin D.n) (i' : Fin V.n) (hil : i'.val = l.val)
    (added : l.val < D.n - E.n) :
    D.inputAt V h x (Fin.castAdd D.k l) = x (Fin.castAdd V.k i') :=
  record.2.1.firstInputs (record.fixes pass) h x l i' hil added

/-- The sample of an interchange or of a passive insertion keeps a
first-block coordinate which the interchange fixes. -/
theorem Move.sample_first {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c)
    (allowed : M.instruction.KeepsRoom) {e : ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), M.instruction = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (x : ℕ → Space (n + k)) (a : ℕ) (j : Fin n) (i : Fin l) (hij : i.val = j.val) (small : j.val < e) :
    M.sample k x a (Fin.castAdd k i) = x a (Fin.castAdd k j) := by
  have kept : M.input k (M.sample k x a) = x a := by
    cases M with
    | affine b c L => exact Move.input_sample_affine b c L x a
    | passive b r z hz => exact Move.input_sample_passive b r z hz x a
    | «section» => exact allowed.elim
  exact (M.input_first fixes _ j i hij small).symm.trans (congrFun kept _)

/-- Erasing the solved block keeps the first block of ordinary inputs. -/
theorem eraseGraphState_first {n k q : ℕ} (x : Space ((n + q) + k)) (i : Fin n) :
    eraseGraphState x (Fin.castAdd k i) = x (Fin.castAdd k (Fin.castAdd q i)) := by
  simp only [eraseGraphState,Fin.append_left]

/-- An actual operation keeping rooms keeps the first-block coordinates of
the anchors that an interchange fixes, read on its index map. -/
theorem ActualStep.firstAnchors {U V : Endpoint source} {j : Instruction} (act : ActualStep U V j)
    (allowed : j.KeepsRoom) {e : ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), j = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (h : U.Earlier V) (a : ℕ) (l : Fin U.n) (i : Fin V.n) (hil : i.val = l.val) (small : l.val < e) :
    V.anchors.point a (Fin.castAdd V.k i) = U.anchors.point (U.indexAt V h a) (Fin.castAdd U.k l) := by
  cases act with
  | absorb U f adm ok pos can =>
    have ie : U.indexAt (U.history.absorb f adm ok pos can).endpoint h =
        fun a => a + (Stage.store_tail U.slots U.anchors f ok U.history.ready can).choose :=
      U.history.absorb_indexAt f adm ok pos can h
    have anchors : (U.history.absorb f adm ok pos can).endpoint.anchors.point a =
        U.anchors.point (a + (Stage.store_tail U.slots U.anchors f ok U.history.ready can).choose) :=
      U.history.absorb_anchors f adm ok pos can a
    rw [ie,anchors]
    exact congrArg (U.anchors.point _) (Fin.ext (by simp [hil]))
  | move U M ok points =>
    have ie : U.indexAt (U.afterMove M ok points) h = id := U.history.move_indexAt M ok points h
    have anchors : (U.afterMove M ok points).anchors.point = M.sample U.k U.anchors.point :=
      U.history.move_anchors M ok points
    rw [ie,anchors]
    exact M.sample_first allowed fixes U.anchors.point a l i hil small
  | solve H idx reg ok s strict along =>
    have ie : H.endpoint.indexAt (H.implicit idx reg ok s strict along).endpoint h = s :=
      H.implicit_indexAt idx reg ok s strict along h
    rw [ie,H.implicit_anchors idx reg ok s strict along]
    refine (eraseGraphState_first _ i).trans ?_
    exact congrArg (H.endpoint.anchors.point (s a)) (Fin.ext (by simp [hil]))
  | select U s grows =>
    have ie : U.indexAt (U.selectAnchors s grows) h = s := U.history.subsequence_indexAt s grows h
    have anchors : (U.selectAnchors s grows).anchors.point a = U.anchors.point (s a) := rfl
    rw [ie,anchors]
    exact congrArg (U.anchors.point (s a)) (Fin.ext (by simp [hil]))
  | adjust => exact allowed.elim
  | narrow => exact allowed.elim

namespace Retention.Trace

variable {E D E' D' : Endpoint source}

/-- The added ordinary inputs of the replaying chart are read unchanged
at the end of a replayed continuation. -/
theorem firstInputs {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.Trace r is js) (g : D.Earlier D') (x : Space (D'.n+D'.k)) (l : Fin D.n) (i : Fin D'.n)
    (hil : i.val = l.val) (added : l.val < D.n - E.n) :
    D.inputAt D' g x (Fin.castAdd D.k l) = x (Fin.castAdd D'.k i) := by
  induction h with
  | nil =>
    rw [Endpoint.inputAt_refl]
    exact congrArg x (Fin.ext (by simp [hil]))
  | @cons E D E₁ D₁ E' D' p q r i₀ j is js actual passive record rest ih =>
    have n₁ : D.Earlier D₁ := record.2.1.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have size : D₁.n - E₁.n = D.n - E.n := record.2.2.1.2.2.2.symm
    have bound : l.val < D₁.n := by omega
    let l₁ : Fin D₁.n := ⟨l.val,bound⟩
    have e : D.inputAt D' g = D.inputAt D₁ n₁ ∘ D₁.inputAt D' n₂ := Endpoint.inputAt_trans n₁ n₂
    rw [e,Function.comp_apply,record.firstInputs passive n₁ _ l l₁ rfl added]
    exact ih n₂ x l₁ i hil (by change l.val < D₁.n - E₁.n; omega)
  | @selected E D D₁ E' D' p q r l₀ is js actual passive same _ _ _ rest ih =>
    have n₁ : D.Earlier D₁ := actual.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have size : D₁.n - E.n = D.n - E.n := same.2.2.2.symm
    have bound : l.val < D₁.n := by omega
    let l₁ : Fin D₁.n := ⟨l.val,bound⟩
    have e : D.inputAt D' g = D.inputAt D₁ n₁ ∘ D₁.inputAt D' n₂ := Endpoint.inputAt_trans n₁ n₂
    rw [e,Function.comp_apply,actual.firstInputs (e := D.n - E.n) (fun _ _ _ hj => by cases hj) n₁ _ l l₁ rfl added]
    exact ih n₂ x l₁ i hil (by change l.val < D₁.n - E.n; omega)

/-- The added ordinary coordinates of the anchors at the end of a
replayed continuation of operations keeping rooms are those of the
replaying chart, read on the composed index map. -/
theorem firstAnchors {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.Trace r is js) (allowed : ∀ j ∈ js, j.KeepsRoom) (g : D.Earlier D') (a : ℕ)
    (l : Fin D.n) (i : Fin D'.n) (hil : i.val = l.val) (added : l.val < D.n - E.n) :
    D'.anchors.point a (Fin.castAdd D'.k i) = D.anchors.point (D.indexAt D' g a) (Fin.castAdd D.k l) := by
  induction h generalizing a with
  | @nil E D p =>
    rw [Endpoint.indexAt_refl]
    exact congrArg (D.anchors.point a) (Fin.ext (by simp [hil]))
  | @cons E D E₁ D₁ E' D' p q r i₀ j is js actual passive record rest ih =>
    have n₁ : D.Earlier D₁ := record.2.1.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have size : D₁.n - E₁.n = D.n - E.n := record.2.2.1.2.2.2.symm
    have bound : l.val < D₁.n := by omega
    let l₁ : Fin D₁.n := ⟨l.val,bound⟩
    have e : D.indexAt D' g = D.indexAt D₁ n₁ ∘ D₁.indexAt D' n₂ := Endpoint.indexAt_trans n₁ n₂
    rw [ih (fun j hj => allowed j (by simp [hj])) n₂ a l₁ i hil (by change l.val < D₁.n - E₁.n; omega),
      e,Function.comp_apply]
    exact record.2.1.firstAnchors (allowed j (by simp)) (record.fixes passive) n₁ _ l l₁ rfl added
  | @selected E D D₁ E' D' p q r l₀ is js actual passive same _ _ _ rest ih =>
    have n₁ : D.Earlier D₁ := actual.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have size : D₁.n - E.n = D.n - E.n := same.2.2.2.symm
    have bound : l.val < D₁.n := by omega
    let l₁ : Fin D₁.n := ⟨l.val,bound⟩
    have e : D.indexAt D' g = D.indexAt D₁ n₁ ∘ D₁.indexAt D' n₂ := Endpoint.indexAt_trans n₁ n₂
    rw [ih (fun j hj => allowed j (by simp [hj])) n₂ a l₁ i hil (by change l.val < D₁.n - E.n; omega),
      e,Function.comp_apply]
    exact actual.firstAnchors (allowed .select (by simp)) (e := D.n - E.n) (fun _ _ _ hj => by cases hj)
      n₁ _ l l₁ rfl added

end Retention.Trace

#print axioms ActualStep.firstInputs
#print axioms Retention.StepRecord.fixes
#print axioms Retention.StepRecord.firstInputs
#print axioms Move.sample_first
#print axioms eraseGraphState_first
#print axioms ActualStep.firstAnchors
#print axioms Retention.Trace.firstInputs
#print axioms Retention.Trace.firstAnchors

end Hilbert16.CleanRoom
