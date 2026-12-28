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
import Hilbert16.PackageProofs.FiniteChildIsolation.RealIdentity
import Hilbert16.PackageProofs.FiniteChildIsolation.ThresholdFloor
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
# Assembly of one finite child isolation

The later coupled prefix, its isolation estimate and the placement of its
collar beyond the earlier children's collars give the isolation package; one
common numerical floor makes every eventual statement hold at ready points.
Source: 03-separation.tex:1065–1116.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FiniteChildIsolation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The isolation record uses the prescribed next prefix and retains the
supplied numerical isolation constants. -/
theorem leaf_child_isolation_with_next {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m)
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (extension : LaterRequestExtension G.request next.request)
    (same : SamePacketPath G.test next.test)
    (anchor : G.test.workingAnchor ≤ next.test.workingAnchor)
    (lifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (joins : ∀ sign j, j < p →
      next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
      ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
        (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u)
    (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
      (childIsolationFormula C sign p ell a)
        (next.test.admittedRegion next.coupled.bounds.threshold sign p .collar))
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
    ∃ I : ChildIsolation G a earlier hp,
      I.next = next ∧ I.constant = constant ∧ I.precision = precision := by
  classical
  have hS : (earlierChildSet C p ell a).Finite := earlierChildSet_finite C p ell a
  -- Eventual readiness of the old threshold and of every earlier child's threshold.
  have holdReady : ∀ᶠ u in atTop,
      G.control.far.threshold.Ready G.test.path u :=
    Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold (G := G.coupled) G.control.far ()
  have hearlyReady : ∀ᶠ u in atTop,
      ∀ c : ↥(earlierChildSet C p ell a),
        (earlier c.1 c.2).far.threshold.Ready G.test.path u :=
    (@Filter.eventually_all ℝ ↥(earlierChildSet C p ell a) hS atTop
      (fun c u => (earlier c.1 c.2).far.threshold.Ready G.test.path u)).mpr
      (fun c => Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold (G := G.coupled) (earlier c.1 c.2).far ())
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
  -- One floor past all eventual statements.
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
  obtain ⟨U, hAll⟩ := eventually_atTop.mp (hall.and
    ((eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)).and
      (eventually_ge_atTop (next.test.workingAnchor - next.request.backstep))))
  have hU := fun u (hu : U ≤ u) => (hAll u hu).1
  obtain ⟨far, -, hfloor⟩ := exists_coupled_threshold_real_floor next.control.far U
  refine ⟨{
    next := next
    request_extension := extension
    same_path := same
    anchor := anchor
    lifts := lifts
    joins := joins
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
        (path_start_lt_of_band_mem next.test.geometry hz.1).le
      exact (hU z.re (hfloor () z.re hstart hready).le).2.2.2 ⟨c, hc⟩ sign z rfl hz
    evaluation := fun sign => (evaluation sign).restrict fun z hz => by
      have hstart := (path_start_lt_of_band_mem next.test.geometry hz.1.1).le
      exact ⟨hz.1, (hAll z.re (hfloor () z.re hstart hz.2).le).2.2, far.packet_ready () z.re hz.2⟩
    isolation := by
      intro sign z hz hready
      have hstart : next.test.path.start ≤ z.re :=
        (path_start_lt_of_band_mem next.test.geometry hz.1).le
      exact (hU z.re (hfloor () z.re hstart hready).le).2.2.1 sign z hz rfl
    real_identity := by
      intro sign u h1 h2 hready
      have hstart : next.test.path.start ≤ u :=
        (path_start_lt_of_coupledDomain_mem next.test.geometry h2).le
      have hu := hAll u (hfloor () u hstart hready).le
      exact child_real_identity G a hp next same lifts sign u h1 h2
        ⟨hu.2.1, G.control.far.packet_ready () u hu.1.1⟩
        ⟨hu.2.2, far.packet_ready () u hready⟩ }, rfl, rfl, rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
