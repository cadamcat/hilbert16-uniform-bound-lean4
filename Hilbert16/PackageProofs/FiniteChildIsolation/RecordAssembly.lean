import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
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

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem childIsolation_of_parts {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m) (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
    (words : HeldDemandsKept G.request R')
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (hnext : next.history = V.next G.history R' hr words)
    (hreal : ∀ sign (u : ℝ),
      (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign ⟨p.val + 1, hp⟩ →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u *
        Complex.exp ((a : ℂ) * (G.test.geometry.determination sign C.firstBand).scale p u))
    (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
      (childIsolationFormula C sign p ell a)
      ((next.test.geometry.room sign p).collar ∩
        (next.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∩
        (next.evaluation ()).domain sign (PacketLabel.child p (prefixCoefficients ell p) a)))
    (constant precision : ℝ) (hconstant : 0 < constant) (hprecision : 0 < precision)
    (hisolation : ∀ᶠ u in atTop, ∀ sign z,
      z ∈ (next.test.geometry.room sign p).collar ∩
        (next.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∩
        (next.evaluation ()).domain sign (PacketLabel.child p (prefixCoefficients ell p) a) →
      z.re = u →
        ‖(evaluation sign).jet [] z‖ ≤
          constant * Real.exp (-precision * next.test.path.joinCost p u))
    (hdomains : ∀ᶠ u in atTop, ∀ sign z,
      z ∈ (next.test.geometry.room sign p).collar → z.re = u →
        z ∈ (next.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∧
        z ∈ (next.evaluation ()).domain sign (PacketLabel.child p (prefixCoefficients ell p) a))
    (hcollar : ∀ c (hc : c ∈ earlierChildSet C p ell a), ∀ᶠ u in atTop, ∀ sign (z : ℂ),
      z.re = u → z ∈ (next.test.geometry.room sign p).collar →
      z ∈ ((earlier c hc).selected.geometry.room sign p).fringe ∧
        ((earlier c hc).selected.geometry.room sign p).good z.re +
          ((earlier c hc).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    Nonempty (ChildIsolation G a earlier hp) := by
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
      ((∀ sign z,
        z ∈ (next.test.geometry.room sign p).collar ∩
        (next.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∩
        (next.evaluation ()).domain sign (PacketLabel.child p (prefixCoefficients ell p) a) →
        z.re = u →
          ‖(evaluation sign).jet [] z‖ ≤
            constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ sign z,
          z ∈ (next.test.geometry.room sign p).collar → z.re = u →
            z ∈ (next.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∧
            z ∈ (next.evaluation ()).domain sign
              (PacketLabel.child p (prefixCoefficients ell p) a))) ∧
      (∀ c : ↥(earlierChildSet C p ell a), ∀ sign (z : ℂ),
        z.re = u → z ∈ (next.test.geometry.room sign p).collar →
          z ∈ ((earlier c.1 c.2).selected.geometry.room sign p).fringe ∧
            ((earlier c.1 c.2).selected.geometry.room sign p).good z.re +
              ((earlier c.1 c.2).selected.geometry.room sign p).collarWidth z.re <
                signedHeight sign z) :=
    holdReady.and (hearlyReady.and ((hisolation.and hdomains).and hcollarAll))
  -- Include both window starts when choosing the common floor.
  obtain ⟨U, hAll⟩ := eventually_atTop.mp (hall.and
    ((eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)).and
      (eventually_ge_atTop (next.test.workingAnchor - next.request.backstep))))
  have hU := fun u (hu : U ≤ u) => (hAll u hu).1
  obtain ⟨far, -, hfloor⟩ := exists_coupled_threshold_real_floor next.control.far U
  refine ⟨{
    next := next
    request_extension := by
      have h := V.compatible G.history R' hr words
      rw [← hnext] at h
      exact h
    same_path := by
      have h := V.same_path G.history R' hr words
      rw [← hnext] at h
      exact h
    anchor := by
      have h := V.anchor G.history R' hr words
      rw [← hnext] at h
      exact h
    lifts := by
      have h := V.lifts G.history R' hr words
      rw [← hnext] at h
      exact h
    joins := by
      intro sign j hj
      have h := V.joins G.history R' hr words sign j (G.control.retained_joins j hj)
      rw [← hnext] at h
      exact h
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
      have hstart : next.test.path.start ≤ z.re :=
        (path_start_lt_of_band_mem next.test.geometry hz.1.1).le
      have hd := (hU z.re (hfloor () z.re hstart hz.2).le).2.2.1.2 sign z hz.1 rfl
      exact ⟨⟨hz.1, hd.1⟩, hd.2⟩
    isolation := by
      intro sign z hz hready
      have hstart : next.test.path.start ≤ z.re :=
        (path_start_lt_of_band_mem next.test.geometry hz.1).le
      have hu := hU z.re (hfloor () z.re hstart hready).le
      have hd := hu.2.2.1.2 sign z hz rfl
      exact hu.2.2.1.1 sign z ⟨⟨hz, hd.1⟩, hd.2⟩ rfl
    real_identity := by
      intro sign u h1 h2 hready
      have hstart : next.test.path.start ≤ u :=
        (path_start_lt_of_coupledDomain_mem next.test.geometry h2).le
      have hu := hAll u (hfloor () u hstart hready).le
      exact hreal sign u h1 h2
        ⟨hu.2.1, G.control.far.packet_ready () u hu.1.1⟩
        ⟨hu.2.2, far.packet_ready () u hready⟩ }⟩

end Hilbert16.PackageProofs.FiniteChildIsolation
