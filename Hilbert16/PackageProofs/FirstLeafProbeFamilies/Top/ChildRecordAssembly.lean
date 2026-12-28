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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRecordThresholds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RealChildIdentity
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
# Finite isolation on a prescribed coupled successor

The actual next prefix is retained when eventual scalar isolation and earlier
collar placement are assembled. A larger threshold supplies every finite
readiness condition without changing that prefix.
Source: 03-separation.tex:1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open ChildRecordThresholds
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Assemble isolation while retaining exactly the supplied next prefix. -/
theorem probe_child_isolation_on_prefix {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m)
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (extension : LaterRequestExtension G.request next.request)
    (same : SamePacketPath G.test next.test)
    (anchor : G.test.workingAnchor ≤ next.test.workingAnchor)
    (lifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (joins : ∀ sign j, j < p → next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
      ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
        (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u)
    (start : ℝ) (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
      (childIsolationFormula C sign p ell a) {z ∈ (next.test.geometry.room sign p).collar | start ≤ z.re})
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (isolation : ∀ᶠ u in atTop, ∀ sign z, z ∈ (next.test.geometry.room sign p).collar →
      z.re = u → ‖(evaluation sign).jet [] z‖ ≤ K * Real.exp (-c * next.test.path.joinCost p u))
    (collars : ∀ t (ht : t ∈ earlierChildSet C p ell a), ∀ᶠ u in atTop, ∀ sign (z : ℂ),
      z.re = u → z ∈ (next.test.geometry.room sign p).collar →
      z ∈ ((earlier t ht).selected.geometry.room sign p).fringe ∧
        ((earlier t ht).selected.geometry.room sign p).good z.re +
          ((earlier t ht).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    ∃ I : ChildIsolation G a earlier hp, I.next = next ∧ I.constant = K ∧ I.precision = c := by
  classical
  have hfinite := earlierChildSet_finite C p ell a
  letI : Fintype (earlierChildSet C p ell a) := hfinite.fintype
  have old : ∀ᶠ u in atTop, G.control.far.threshold.Ready G.test.path u :=
    Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold G.control.far ()
  have previous : ∀ᶠ u in atTop, ∀ t : earlierChildSet C p ell a,
      (earlier t.val t.property).far.threshold.Ready G.test.path u :=
    Filter.eventually_all.mpr fun t =>
      Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold
        (earlier t.val t.property).far ()
  have placement : ∀ᶠ u in atTop, ∀ t : earlierChildSet C p ell a, ∀ sign (z : ℂ),
      z.re = u → z ∈ (next.test.geometry.room sign p).collar →
      z ∈ ((earlier t.val t.property).selected.geometry.room sign p).fringe ∧
        ((earlier t.val t.property).selected.geometry.room sign p).good z.re +
          ((earlier t.val t.property).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z :=
    Filter.eventually_all.mpr fun t => collars t.val t.property
  have events := old.and (previous.and (isolation.and placement))
  obtain ⟨U, hAll⟩ := eventually_atTop.mp (events.and ((eventually_ge_atTop start).and
    ((eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)).and
      (eventually_ge_atTop (next.test.workingAnchor - next.request.backstep)))))
  have hU := fun u (hu : U ≤ u) => (hAll u hu).1
  obtain ⟨far, _, hfloor⟩ := exists_coupled_threshold_real_floor next.control.far U
  let I : ChildIsolation G a earlier hp := {
    next := next
    request_extension := extension
    same_path := same
    anchor := anchor
    lifts := lifts
    joins := joins
    constant := K
    constant_positive := hK
    precision := c
    precision_positive := hc
    far := far
    old_ready := fun u hs hr => (hU u (hfloor () u hs hr).le).1
    earlier_ready := fun t ht u hs hr => (hU u (hfloor () u hs hr).le).2.1 ⟨t, ht⟩
    earlier_collar := by
      intro t ht sign z hz hr
      have hs := (path_start_lt_of_band_mem next.test.geometry hz.1).le
      exact (hU z.re (hfloor () z.re hs hr).le).2.2.2 ⟨t, ht⟩ sign z rfl hz
    evaluation := fun sign => (evaluation sign).restrict fun z hz => by
      have hs := (path_start_lt_of_band_mem next.test.geometry hz.1.1).le
      exact ⟨hz.1, (hAll z.re (hfloor () z.re hs hz.2).le).2.1⟩
    isolation := by
      intro sign z hz hr
      have hs := (path_start_lt_of_band_mem next.test.geometry hz.1).le
      exact (hU z.re (hfloor () z.re hs hr).le).2.2.1 sign z hz rfl
    real_identity := fun sign u h₀ h₁ hr => by
      have hs := (path_start_lt_of_coupledDomain_mem next.test.geometry h₁).le
      have hu := hAll u (hfloor () u hs hr).le
      exact probe_child_real_identity G a hp next same lifts sign u h₀ h₁
        ⟨hu.2.2.1, G.control.far.packet_ready () u hu.1.1⟩
        ⟨hu.2.2.2, far.packet_ready () u hr⟩ }
  exact ⟨I, rfl, rfl, rfl⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
