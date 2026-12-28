import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.ChildIsolationEstimate
/-!
# The finite child isolation from its parts on a successor state

`childIsolation_of_parts` with the later state given by its relations to the parent (request
extension, same path, anchor, lifts, retained joins) instead of `V.next`, as successor families
provide them; the next prefix is the given one.
Source: 03-separation.tex:146–147,199–205,1065–1116.
-/

noncomputable section

namespace Hilbert16.Separation

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

private theorem childIsolation_eventually_ready
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    (G : CoupledFamily A E p ell) (far : CoupledFarThreshold G) (i : ι) :
    ∀ᶠ u in atTop, far.threshold.Ready (A.test i).path u := by
  change ∀ᶠ u in atTop,
    ∀ e ∈ far.threshold.comparisons, e.2 ≤ e.1.eval (A.test i).path u
  apply (eventually_all_finite (List.finite_toSet far.threshold.comparisons)).mpr
  intro e he
  obtain ⟨t, ht, hexpr⟩ := far.expressions e he
  have h := (A.comparisons_diverge i t ht).eventually (eventually_ge_atTop e.2)
  rw [← hexpr] at h
  exact h

private theorem childIsolation_smallest_log_of_start_le
    {P : FreePath F} {u : ℝ} (hstart : P.start ≤ u) :
    P.referenceLog P.smallestNode u = Real.exp u := by
  have h : Set.EqOn (P.referenceLog P.smallestNode) Real.exp (Set.Ioi P.start) :=
    fun v hv => P.smallest_log v hv
  apply h.closure (P.referenceLog_smooth P.smallestNode).continuous Real.continuous_exp
  simpa only [closure_Ioi, Set.mem_Ici] using hstart

private theorem childIsolation_exists_real_floor
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    (G : CoupledFamily A E p ell) (base : CoupledFarThreshold G) (U : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u →
        far.threshold.Ready (A.test i).path u → U < u := by
  let far : CoupledFarThreshold G := {
    threshold := ⟨base.threshold.comparisons ++ A.threshold.comparisons.map
      (fun e => (e.1, max e.2 (Real.exp (U + 1))))⟩
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact base.expressions e he
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
        exact ⟨t, ht, rfl⟩
    packet_ready := by
      intro i u hready
      apply base.packet_ready i u
      intro e he
      exact hready e (List.mem_append_left _ he)
  }
  refine ⟨far, ?_, ?_⟩
  · intro i u hready
    intro e he
    exact hready e (List.mem_append_left _ he)
  · intro i u hstart hready
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
    have hclock : Real.exp (U + 1) ≤ e.1.eval (A.test i).path u :=
      (le_max_right e.2 (Real.exp (U + 1))).trans
        (hready (e.1, max e.2 (Real.exp (U + 1)))
          (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
    rw [hexpr] at hclock
    change Real.exp (U + 1) ≤
      (A.test i).path.referenceLog (A.test i).path.smallestNode u at hclock
    rw [childIsolation_smallest_log_of_start_le hstart] at hclock
    have hu := Real.exp_le_exp.mp hclock
    linarith

/-- The finite child isolation from its parts, on a later state given by its relations.
Source: 03-separation.tex:146–147,199–205,1065–1116. -/
theorem childIsolation_of_parts_successor {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m) (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (hext : LaterRequestExtension G.request next.request)
    (hpath : SamePacketPath G.test next.test)
    (hanchor : G.test.workingAnchor ≤ next.test.workingAnchor)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (hjoins : ∀ sign j, j < p →
      next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
      ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
        (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u)
    (hreal : ∀ sign (u : ℝ),
      (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign ⟨p.val + 1, hp⟩ →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u *
        Complex.exp ((a : ℂ) * (G.test.geometry.determination sign C.firstBand).scale p u))
    (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
      (childIsolationFormula C sign p ell a)
      (next.test.admittedRegion (V.state next.history).bounds.threshold sign p .collar))
    (constant precision : ℝ) (hconstant : 0 < constant) (hprecision : 0 < precision)
    (hisolation : ∀ᶠ u in atTop, ∀ sign z,
      z ∈ (next.test.geometry.room sign p).collar → z.re = u →
        ‖(evaluation sign).jet [] z‖ ≤
          constant * Real.exp (-precision * next.test.path.joinCost p u))
    (hcollar : ∀ c (hc : c ∈ earlierChildSet C p ell a), ∀ᶠ u in atTop, ∀ sign (z : ℂ),
      z.re = u → z ∈ (next.test.geometry.room sign p).collar →
      z ∈ ((earlier c hc).selected.geometry.room sign p).fringe ∧
        ((earlier c hc).selected.geometry.room sign p).good z.re +
          ((earlier c hc).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    ∃ I : ChildIsolation G a earlier hp, I.next = next := by
  classical
  have hS : (earlierChildSet C p ell a).Finite := earlierChildSet_finite C p ell a
  have holdReady : ∀ᶠ u in atTop,
      G.control.far.threshold.Ready G.test.path u :=
    childIsolation_eventually_ready G.coupled G.control.far ()
  have hearlyReady : ∀ᶠ u in atTop,
      ∀ c : ↥(earlierChildSet C p ell a),
        (earlier c.1 c.2).far.threshold.Ready G.test.path u :=
    (@Filter.eventually_all ℝ ↥(earlierChildSet C p ell a) hS atTop
      (fun c u => (earlier c.1 c.2).far.threshold.Ready G.test.path u)).mpr
      (fun c => childIsolation_eventually_ready G.coupled (earlier c.1 c.2).far ())
  have hcollarAll : ∀ᶠ u in atTop,
      ∀ c : ↥(earlierChildSet C p ell a), ∀ sign (z : ℂ),
        z.re = u → z ∈ (next.test.geometry.room sign p).collar →
          z ∈ ((earlier c.1 c.2).selected.geometry.room sign p).fringe ∧
            ((earlier c.1 c.2).selected.geometry.room sign p).good z.re +
              ((earlier c.1 c.2).selected.geometry.room sign p).collarWidth z.re <
                signedHeight sign z :=
    (@Filter.eventually_all ℝ ↥(earlierChildSet C p ell a) hS atTop
      (fun c u => ∀ sign (z : ℂ), z.re = u →
        z ∈ (next.test.geometry.room sign p).collar →
          z ∈ ((earlier c.1 c.2).selected.geometry.room sign p).fringe ∧
            ((earlier c.1 c.2).selected.geometry.room sign p).good z.re +
              ((earlier c.1 c.2).selected.geometry.room sign p).collarWidth z.re <
                signedHeight sign z)).mpr
      (fun c => hcollar c.1 c.2)
  have hall : ∀ᶠ u in atTop,
      (G.control.far.threshold.Ready G.test.path u) ∧
      (∀ c : ↥(earlierChildSet C p ell a),
        (earlier c.1 c.2).far.threshold.Ready G.test.path u) ∧
      (∀ sign z,
        z ∈ (next.test.geometry.room sign p).collar → z.re = u →
          ‖(evaluation sign).jet [] z‖ ≤
            constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
      (∀ c : ↥(earlierChildSet C p ell a), ∀ sign (z : ℂ),
        z.re = u → z ∈ (next.test.geometry.room sign p).collar →
          z ∈ ((earlier c.1 c.2).selected.geometry.room sign p).fringe ∧
            ((earlier c.1 c.2).selected.geometry.room sign p).good z.re +
              ((earlier c.1 c.2).selected.geometry.room sign p).collarWidth z.re <
                signedHeight sign z) :=
    holdReady.and (hearlyReady.and (hisolation.and hcollarAll))
  -- Include both window starts when choosing the common floor.
  obtain ⟨U, hw⟩ := eventually_atTop.mp ((hall.and
    ((eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)).and
      (eventually_ge_atTop (next.test.workingAnchor - next.request.backstep)))).and
      (childIsolation_eventually_inWindow (V := V) next.history))
  have hAll := fun u (hu : U ≤ u) => (hw u hu).1
  have hU := fun u (hu : U ≤ u) => (hAll u hu).1
  obtain ⟨far, -, hfloor⟩ := childIsolation_exists_real_floor next.coupled next.control.far U
  refine ⟨{
    next := next
    request_extension := hext
    same_path := hpath
    anchor := hanchor
    lifts := hlifts
    joins := hjoins
    constant := constant
    constant_positive := hconstant
    precision := precision
    precision_positive := hprecision
    far := far
    old_ready := by
      intro u hstart hready
      exact (hU u (hfloor () u hstart hready).le).1
    earlier_ready := by
      intro c hc u hstart hready
      exact (hU u (hfloor () u hstart hready).le).2.1 ⟨c, hc⟩
    earlier_collar := by
      intro c hc sign z hz hready
      have hstart : next.test.path.start ≤ z.re :=
        (next.test.geometry.path_start.trans_lt (by
          simpa only [next.test.geometry.common_start] using hz.1.1)).le
      exact (hU z.re (hfloor () z.re hstart hready).le).2.2.2 ⟨c, hc⟩ sign z rfl hz
    evaluation := fun sign => (evaluation sign).restrict fun z hz => by
      have start : next.test.path.start ≤ z.re :=
        (next.test.geometry.path_start.trans_lt (by
          simpa only [next.test.geometry.common_start] using hz.1.1.1)).le
      exact ⟨hz.1, (hw z.re (hfloor () z.re start hz.2).le).2⟩
    isolation := by
      intro sign z hz hready
      have hstart : next.test.path.start ≤ z.re :=
        (next.test.geometry.path_start.trans_lt (by
          simpa only [next.test.geometry.common_start] using hz.1.1)).le
      exact (hU z.re (hfloor () z.re hstart hready).le).2.2.1 sign z hz rfl
    real_identity := by
      intro sign u h1 h2 hready
      have hstart : next.test.path.start ≤ u :=
        (path_start_lt_of_coupledDomain_mem next.test.geometry h2).le
      have hu := hAll u (hfloor () u hstart hready).le
      exact hreal sign u h1 h2
        ⟨hu.2.1, G.control.far.packet_ready () u hu.1.1⟩
        ⟨hu.2.2, far.packet_ready () u hready⟩ }, rfl⟩

end Hilbert16.Separation
