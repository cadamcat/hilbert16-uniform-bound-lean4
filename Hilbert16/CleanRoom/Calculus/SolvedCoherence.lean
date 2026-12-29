import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.LabelPull
/-! # Coherence of the solved slots

The primitive determination of a solved mark is the old one of its erased tag together with the path of the mark. A
recorded sheet of a band carries the real determination of the chart when it names no path, and the old determination of
its path otherwise, so two recorded marks of one band with one path are equal; the central roots name no path. Two
representatives of a band atom with one primitive determination are therefore representatives at one mark, and have one
germ. At the terminal depth the raws are read by their ordinary coefficients, which do not depend on the mark. So every
atom of a solved slot has one germ at matching primitive determinations, for every plan and every order, with no
threshold. Source: `04-calculus.tex:90–109,223–241,905–939,998–1004,1068–1076`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Germs

variable {L : Type} {d : ℕ}

/-- Two representatives at one tag have one germ. -/
theorem germ_eq_of_tag {f : LiftedFunction L d} {t : L} {y : ComplexSpace d} (r r' : RepresentativeAt f t y) :
    f.value r.representative =ᶠ[𝓝 y] f.value r'.representative := by
  filter_upwards [(f.domain_open _).mem_nhds r.contains, (f.domain_open _).mem_nhds r'.contains] with w h h'
  exact f.overlap _ _ (r.same_lift.trans r'.same_lift.symm) ⟨h, h'⟩

end Germs

section Path

variable {m k : ℕ} {F : FlagSignature m k}

/-- Every atom of a core has one germ at two representatives of one input whose marks have one path.
Source: `04-calculus.tex:223–241,927–939`. -/
def PathGerms {L Mark : Type} {d : ℕ} {c : Space d} (Z : PacketCore L F d c) (path : L → Mark) : Prop :=
  ∀ (a : PacketAtom Z) (t t' : L) (y : ComplexSpace (d + k)) (r : RepresentativeAt a.function t y)
    (r' : RepresentativeAt a.function t' y), path t = path t' →
    a.function.value r.representative =ᶠ[𝓝 y] a.function.value r'.representative

/-- A core whose atoms have one germ along one path, and whose primitive determination names the path, is coherent at
every order for every plan, with no threshold. Source: `04-calculus.tex:223–241,663–694,927–939`. -/
theorem PathGerms.coherence {L Mark : Type} {d : ℕ} {c : Space d} {Z : PacketCore L F d c} {path : L → Mark}
    (germs : PathGerms Z path) (named : ∀ t t', Z.primitiveLift t = Z.primitiveLift t' → path t = path t')
    (order : ℕ) (plan : ∀ R : PacketRequest m d k c, PlannedPacketRequest Z R) : PacketCoherence Z order plan where
  identifies R R' ι ι' A A' E E' _ _ := by
    refine ⟨⟨[]⟩, ⟨[]⟩, fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil, ?_⟩
    intro i i' z a _ _ _ _ jets same _ _ _ _ r r'
    have input := TestsJetEquivalent.input_eq jets
    let moved : RepresentativeAt a.function (a.evaluation (E' i')).lift ((A.test i).input z) :=
      ⟨r'.representative, by rw [input]; exact r'.contains, r'.same_lift⟩
    exact germs a _ _ _ r moved (named _ _ same)
  identifies_flag R R' ι ι' A A' E E' _ _ := by
    refine ⟨⟨[]⟩, ⟨[]⟩, fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil, ?_⟩
    intro i i' z a _ _ _ _ jets same _ _ _ _ r r'
    have input := TestsJetEquivalent.input_eq jets
    let moved : RepresentativeAt a.function (a.evaluation (E' i')).lift ((A.test i).input z) :=
      ⟨r'.representative, by rw [input]; exact r'.contains, r'.same_lift⟩
    exact germs a.toAtom _ _ _ r moved (named _ _ same)

/-- At a leaf whose representatives lie over the coefficient domain, every two representatives have one germ.
Source: `04-calculus.tex:90–109,1068–1076`. -/
theorem leaf_germ {L : Type} {d : ℕ} {c : Space d} (A : PacketAtlas L F d c) (sign : Bool) (ν : Space m)
    (room : ∀ s w, w ∈ (A.raw sign (PacketLabel.leaf m ν)).domain s →
      (fun j => w (Fin.castAdd k j)) ∈ (A.coefficient sign ν).domain)
    {t t' : L} {y : ComplexSpace (d + k)} (r : RepresentativeAt (A.raw sign (PacketLabel.leaf m ν)) t y)
    (r' : RepresentativeAt (A.raw sign (PacketLabel.leaf m ν)) t' y) :
    (A.raw sign (PacketLabel.leaf m ν)).value r.representative =ᶠ[𝓝 y]
      (A.raw sign (PacketLabel.leaf m ν)).value r'.representative := by
  filter_upwards [((A.raw sign _).domain_open _).mem_nhds r.contains,
    ((A.raw sign _).domain_open _).mem_nhds r'.contains] with w h h'
  rw [A.terminal_identity sign ν _ w h (room _ w h), A.terminal_identity sign ν _ w h' (room _ w h')]

end Path

/-- Two marks of one band which obey the rule of the recorded sheets and name one path are equal.
Source: `04-calculus.tex:95–109,223–241,998–1004`. -/
theorem markRule_eq {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {tag : Tag} {sign : Bool} {band : Fin m}
    {t t' : PathLift Tag k} {y y' : ComplexSpace (n + k)} (h : MarkRule S old tag sign band t y)
    (h' : MarkRule S old tag sign band t' y') (same : t.2 = t'.2) : t = t' := by
  obtain ⟨s, p⟩ := t
  obtain ⟨s', p'⟩ := t'
  change p = p' at same
  subst same
  rcases p with _ | p
  · exact Prod.ext (h.2.trans h'.2.symm) rfl
  · exact Prod.ext (h.2.1.trans h'.2.1.symm) rfl

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A representative of a band sheet of the graph obeys the rule of the recorded sheets at its points. -/
theorem atDepth_markRule (sign : Bool) (j : Fin m) (g : (G.graph.atDepth sign j.castSucc).Representative)
    (y : ComplexSpace (n + k)) (hy : y ∈ (G.graph.atDepth sign j.castSucc).domain g) :
    MarkRule S G.old G.tag sign j ((G.graph.atDepth sign j.castSucc).tag g) y := by
  have e : G.graph.atDepth sign j.castSucc =
      coherentBandAtlas (fun a : RecordedIndex S G.centre G.rule sign j => a.sheet) RecordedIndex.mark
        (RecordedIndex.agree G.scheme.unique) := recordedGraph_atDepth sign j
  revert g
  rw [e]
  intro g hy
  exact (g.property.kept y hy).1

/-- The central roots of the graph name no path and carry the real determination of the chart. -/
theorem central_tag (g : G.graph.central.Representative) (y : ComplexSpace (n + k))
    (hy : y ∈ G.graph.central.domain g) : G.graph.central.tag g = (G.tag, none) := by
  have e : G.graph.central = recordedCentral S G.centre G.rule G.scheme.unique := rfl
  revert g
  rw [e]
  rintro ⟨sign, a⟩ hy
  have rule := (a.property.kept y hy).1
  have nameless := a.property.first rfl
  change MarkRule S G.old G.tag sign S.context.firstBand a.mark y at rule
  change a.mark.2 = none at nameless
  change a.mark = (G.tag, none)
  revert rule nameless
  generalize a.mark = mark
  rcases mark with ⟨s, _ | p⟩
  · intro rule _
    exact Prod.ext rule.2 rfl
  · intro _ nameless
    exact absurd nameless (by simp)

/-- A function pulled back along a band sheet has one germ at two marks with one path. -/
theorem band_germ (sign : Bool) (j : Fin m) (f : LiftedFunction Tag ((n + q) + k)) {t t' : G.graph.Lift}
    {y : ComplexSpace (n + k)} (r : RepresentativeAt ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f) t y)
    (r' : RepresentativeAt ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f) t' y)
    (same : G.markPath t = G.markPath t') :
    ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f).value r.representative =ᶠ[𝓝 y]
      ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f).value r'.representative := by
  have rule := G.atDepth_markRule sign j r.representative.graph y r.contains.1
  have rule' := G.atDepth_markRule sign j r'.representative.graph y r'.contains.1
  have tagged : (G.graph.atDepth sign j.castSucc).tag r.representative.graph = t := r.same_lift
  have tagged' : (G.graph.atDepth sign j.castSucc).tag r'.representative.graph = t' := r'.same_lift
  rw [tagged] at rule
  rw [tagged'] at rule'
  obtain rfl : t = t' := markRule_eq rule rule' same
  exact germ_eq_of_tag r r'

/-- The same for a pulled function cut to an open set. -/
theorem band_germ_cut (sign : Bool) (j : Fin m) (f : LiftedFunction Tag ((n + q) + k)) {U : Set (ComplexSpace (n + k))}
    (hU : IsOpen U) {t t' : G.graph.Lift} {y : ComplexSpace (n + k)}
    (r : RepresentativeAt (Stage.liftedCut ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f) U hU) t y)
    (r' : RepresentativeAt (Stage.liftedCut ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f) U hU) t' y)
    (same : G.markPath t = G.markPath t') :
    (Stage.liftedCut ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f) U hU).value r.representative =ᶠ[𝓝 y]
      (Stage.liftedCut ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase f) U hU).value r'.representative :=
  G.band_germ sign j f ⟨r.representative, r.contains.1, r.same_lift⟩ ⟨r'.representative, r'.contains.1, r'.same_lift⟩
    same

/-- A function pulled back along the central roots has one germ at any two representatives. -/
theorem central_germ (f : LiftedFunction Tag ((n + q) + k)) {t t' : G.graph.Lift} {y : ComplexSpace (n + k)}
    (r : RepresentativeAt (G.graph.central.pullback G.graph.erase f) t y)
    (r' : RepresentativeAt (G.graph.central.pullback G.graph.erase f) t' y) :
    (G.graph.central.pullback G.graph.erase f).value r.representative =ᶠ[𝓝 y]
      (G.graph.central.pullback G.graph.erase f).value r'.representative := by
  have tagged : t = (G.tag, none) :=
    r.same_lift.symm.trans (G.central_tag r.representative.graph y r.contains.1)
  have tagged' : t' = (G.tag, none) :=
    r'.same_lift.symm.trans (G.central_tag r'.representative.graph y r'.contains.1)
  obtain rfl : t = t' := tagged.trans tagged'.symm
  exact germ_eq_of_tag r r'

/-- The leaves of label functions pulled back along the graph lie over their coefficient domains. -/
theorem labelAtlas_leaf_room {A : PacketAtlas Tag F (n + q) (Fin.append b u)} (Φ : Stage.LabelFunctions G.graph A)
    (sign : Bool) (ν : Space m) :
    ∀ s w, w ∈ ((Stage.labelAtlas G.graph Φ).raw sign (PacketLabel.leaf m ν)).domain s →
      (fun j => w (Fin.castAdd k j)) ∈ ((Stage.labelAtlas G.graph Φ).coefficient sign ν).domain :=
  fun _ _ h => Stage.leafRoom_leaf h.2

/-- Every atom of an atlas of label functions has one germ at two marks with one path. -/
theorem labelAtlas_germ {A : PacketAtlas Tag F (n + q) (Fin.append b u)} (Φ : Stage.LabelFunctions G.graph A)
    (sign : Bool) (α : PacketLabel m) {t t' : G.graph.Lift} {y : ComplexSpace (n + k)}
    (r : RepresentativeAt ((Stage.labelAtlas G.graph Φ).raw sign α) t y)
    (r' : RepresentativeAt ((Stage.labelAtlas G.graph Φ).raw sign α) t' y) (same : G.markPath t = G.markPath t') :
    ((Stage.labelAtlas G.graph Φ).raw sign α).value r.representative =ᶠ[𝓝 y]
      ((Stage.labelAtlas G.graph Φ).raw sign α).value r'.representative := by
  obtain ⟨depth, β⟩ := α
  rcases Fin.eq_castSucc_or_eq_last depth with ⟨j, rfl⟩ | rfl
  · exact G.band_germ_cut sign j (Φ.raw sign ⟨j.castSucc, β⟩)
      (Stage.leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign ⟨j.castSucc, β⟩) r r' same
  · exact leaf_germ (Stage.labelAtlas G.graph Φ) sign β (G.labelAtlas_leaf_room Φ sign β) r r'

section Label

variable (Q : RealPacketField Tag F (n + q) (Fin.append b u))
  (restrict : PacketRestriction S.context Q.core) (Φ : Stage.LabelFunctions G.graph Q.core.toPacketAtlas)
  (Ψ : ∀ l, Stage.LabelFunctions G.graph (Q.core.backgroundAtlas l))
  (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (Q.core.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
  (positive : ∀ l, (Ψ l).tree.array.IsPositive)
  (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
  (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)

end Label

end SheetGraph

end Hilbert16.CleanRoom
