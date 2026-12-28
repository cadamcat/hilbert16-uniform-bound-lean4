import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Exact cofinal tails of selected working windows
Source: `03-separation.tex:91–112,1065–1116,1211–1287,1335–1427`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m} {c : ℝ}

open private onSameHistory_fields onSameHistory_selected_geometry
  from Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex

/-- An upgraded child retains its rate, contours and threshold under a
cofinal restriction of its original histories. -/
theorem WorkingChildUpgrade.exists_on_cofinal {A B : TerminalWorkingPrefix D p ell}
    (U : WorkingChildUpgrade A c) (index : ℕ → ℕ)
    (paths : ∀ q, (B.source.family.test q).path = (A.source.family.test (index q)).path)
    (anchors : ∀ q, (B.source.family.test q).workingAnchor = (A.source.family.test (index q)).workingAnchor)
    (gate : ∀ e ∈ A.source.family.threshold.comparisons, e ∈ B.source.family.threshold.comparisons)
    (history : ∀ q, (A.member (index q)).history = (B.member q).history)
    (bounds : B.coupling.coupled.bounds.threshold = A.coupling.coupled.bounds.threshold) :
    ∃ V : WorkingChildUpgrade B c, V.precision = U.precision ∧ V.epsilon = U.epsilon ∧ V.far = U.far ∧ V.lead = U.lead := by
  have th q : (A.member (index q)).coupled.bounds.threshold = (B.member q).coupled.bounds.threshold :=
    (A.coupling.threshold (index q)).trans (bounds.symm.trans (B.coupling.threshold q).symm)
  let each q := EarlierChildUpgrade.onSameHistory (U.upgrade (index q)) (history q) (th q)
  have old q := onSameHistory_fields (U.upgrade (index q)) (history q) (th q)
  have geo q (P : ∀ {H : D.pathSupply.History} {l : Fin m},
      AngularNarrowing ((D.pathSupply.state H).family.test ()).geometry l → Prop)
      (h : P (U.upgrade (index q)).selected) : P (each q).selected :=
    onSameHistory_selected_geometry (U.upgrade (index q)) (history q) (th q) P h
  refine ⟨{
    upgrade := each
    constant := U.constant
    constant_bound := fun q => (old q).1.trans_le (U.constant_bound (index q))
    precision := U.precision
    precision_positive := U.precision_positive
    precision_bound := fun q => (U.precision_bound (index q)).trans_eq (old q).2.1.symm
    epsilon := U.epsilon
    epsilon_positive := U.epsilon_positive
    epsilon_bound := fun q => geo q (fun N => U.epsilon ≤ N.geometry.epsilon p) (U.epsilon_bound (index q))
    epsilon_inner := fun q j below => geo q (fun N => U.epsilon ≤ N.geometry.epsilon j) (U.epsilon_inner (index q) j below)
    far := U.far
    far_gate := fun e used => by
      obtain ⟨t, mem, eq⟩ := U.far_gate e used
      exact ⟨t, gate t mem, eq⟩
    lead := U.lead
    lead_nonneg := U.lead_nonneg
    far_ready := fun q u past ready => by
      change (each q).far.threshold.Ready (B.member q).test.path u
      rw [(old q).2.2.1]
      have readyA : U.far.Ready (A.source.family.test (index q)).path u := (paths q) ▸ ready
      have samePath : (B.member q).test.path = (A.member (index q)).test.path :=
        congrArg (fun h => ((D.pathSupply.state h).family.test ()).path) (history q).symm
      rw [samePath]
      exact U.far_ready (index q) u (by rwa [← anchors q]) readyA
    contourRequest := U.contourRequest
    contour := U.contour.reindex index
    contour_request := fun q => by
      change (D.pathSupply.state (each q).contourHistory).request = U.contourRequest
      rw [(old q).2.2.2.1]
      exact U.contour_request (index q)
    contour_test := fun q => by
      change HEq ((D.pathSupply.state (each q).contourHistory).family.test ()) (U.contour.test (index q))
      rw [(old q).2.2.2.1]
      exact U.contour_test (index q)
    selectedError := U.selectedError
    selected_error := fun q u => geo q (fun N => N.geometry.commonStart < u → N.geometry.error.value u ≤ U.selectedError.value u)
      (U.selected_error (index q) u)
    selectedBound := U.selectedBound
    selected_bound := fun q => geo q (fun N => N.geometry.constant ≤ U.selectedBound) (U.selected_bound (index q))
    selected_weight := fun q => geo q (fun N => N.geometry.sideWeight ≤ U.selectedBound) (U.selected_weight (index q))
    selectedPolylog := U.selectedPolylog
    selected_polylog := fun q => geo q (fun N => N.geometry.polylogPower ≤ U.selectedPolylog) (U.selected_polylog (index q))
    selectedBuffer := U.selectedBuffer
    selected_buffer := fun q => geo q (fun N => N.geometry.bufferPower ≤ U.selectedBuffer) (U.selected_buffer (index q)) },
    rfl, rfl, rfl, rfl⟩

/-- A tail leaves all the tests and selected histories unchanged at its
indices. It also retains the thresholds of the original coupled bounds. -/
structure WorkingPrefixTail (P Q : TerminalWorkingPrefix D p ell) (N : ℕ) : Prop where
  request : Q.request = P.request
  source : HEq Q.source (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N))
  control_threshold : Q.coupling.control.far.threshold = P.coupling.control.far.threshold
  bounds_threshold : Q.coupling.coupled.bounds.threshold = P.coupling.coupled.bounds.threshold

namespace WorkingPrefixTail

variable {P Q T : TerminalWorkingPrefix D p ell} {N M : ℕ}

private theorem reindex_congr {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R)
    {f g : ℕ → ℕ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) (eq : f = g) :
    S.reindexCofinal f hf = S.reindexCofinal g hg := by
  subst g
  rfl

theorem refl (P : TerminalWorkingPrefix D p ell) : WorkingPrefixTail P P 0 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  have ids : (fun i : ℕ => i + 0) = id := funext Nat.add_zero
  apply heq_of_eq
  rw [reindex_congr P.source _ tendsto_id ids]
  cases P.source
  rfl

theorem trans (hPQ : WorkingPrefixTail P Q N) (hQT : WorkingPrefixTail Q T M) :
    WorkingPrefixTail P T (M + N) := by
  refine ⟨hQT.request.trans hPQ.request, hQT.source.trans ?_,
    hQT.control_threshold.trans hPQ.control_threshold, hQT.bounds_threshold.trans hPQ.bounds_threshold⟩
  rcases P with ⟨R, S, coupling, window, cert⟩
  rcases Q with ⟨R', S', coupling', window', cert'⟩
  have eq := hPQ.request
  dsimp only at eq
  subst R'
  have source := hPQ.source
  dsimp only at source ⊢
  rw [eq_of_heq source]
  have indices : (fun i : ℕ => i + (M + N)) = fun i => (i + M) + N := by
    funext i
    rw [Nat.add_assoc]
  apply heq_of_eq
  rw [reindex_congr S _ ((tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat M)) indices]
  rfl

/-- The selected histories, paths and readiness inventory of the parent
are retained under an exact cofinal restriction. -/
theorem upgrade (tail : WorkingPrefixTail P Q N) {c : ℝ} (U : WorkingChildUpgrade P c) :
    ∃ V : WorkingChildUpgrade Q c, V.precision = U.precision ∧ V.epsilon = U.epsilon ∧ V.far = U.far ∧ V.lead = U.lead := by
  rcases P with ⟨R, S, coupling, window, cert⟩
  rcases Q with ⟨R', S', coupling', window', cert'⟩
  have eq := tail.request
  dsimp only at eq
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst S'
  let P₀ : TerminalWorkingPrefix D p ell := ⟨R, S, coupling, window, cert⟩
  let Q₀ : TerminalWorkingPrefix D p ell :=
    ⟨R, S.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N), coupling', window', cert'⟩
  have histories (i : ℕ) : (P₀.member (i + N)).history = (Q₀.member i).history := by
    rw [P₀.coupling.history (i + N), Q₀.coupling.history i]
    rfl
  exact Hilbert16.CleanRoom.WorkingChildUpgrade.exists_on_cofinal (A := P₀) (B := Q₀) U (fun i => i + N)
    (fun _ => rfl) (fun _ => rfl) (fun _ h => h) histories tail.bounds_threshold

end WorkingPrefixTail

namespace WorkingPrefixTail

variable {P Q : TerminalWorkingPrefix D p ell} {N : ℕ}

/-- Read any request-independent field of a member test on its original index. -/
theorem testField {α : Sort _} (tail : WorkingPrefixTail P Q N)
    (read : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → α) (i : ℕ) :
    read (Q.source.family.test i) = read (P.source.family.test (i + N)) := by
  rcases P with ⟨R, S, coupling, window, cert⟩
  rcases Q with ⟨R', S', coupling', window', cert'⟩
  have req := tail.request
  dsimp only at req
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source ⊢
  rw [source]
  rfl

/-- The selected lift has the same value after restriction. -/
theorem lift (tail : WorkingPrefixTail P Q N) (i : ℕ) :
    (Q.source.evaluation i).lift = (P.source.evaluation (i + N)).lift := by
  rcases P with ⟨R, S, coupling, window, cert⟩
  rcases Q with ⟨R', S', coupling', window', cert'⟩
  have req := tail.request
  dsimp only at req
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source ⊢
  rw [source]
  rfl

end WorkingPrefixTail

#print axioms WorkingChildUpgrade.exists_on_cofinal
#print axioms WorkingPrefixTail.upgrade

end Hilbert16.CleanRoom
