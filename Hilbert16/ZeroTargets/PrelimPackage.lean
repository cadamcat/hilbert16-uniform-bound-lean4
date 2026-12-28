import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NarrowingStartColumns.Part1
import Hilbert16.Blueprint.Pending.TerminalRealDecay
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
import Hilbert16.Separation.BoundedSlopePackage
import Hilbert16.Separation.ChildIsolationPackage
import Hilbert16.Separation.LargeSlopePackage
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SourceRatiosPackage
import Hilbert16.Separation.TerminalIsolationPackage
import Hilbert16.Separation.WeightedMaximumPackage
import Hilbert16.Separation.WideRectanglePackage
import Hilbert16.ZeroTargets.Basic
import Hilbert16.ZeroTargets.ChildColumns.MovedChildColumns
import Hilbert16.ZeroTargets.ChildZero
import Hilbert16.ZeroTargets.DepthInduction
import Hilbert16.ZeroTargets.DetGap
import Hilbert16.ZeroTargets.EarlierFold
import Hilbert16.ZeroTargets.GrowthTransfer
import Hilbert16.ZeroTargets.MovedColumnsPackage
import Hilbert16.ZeroTargets.RoomRay
import Hilbert16.ZeroTargets.SelectedTest
import Hilbert16.ZeroTargets.SiblingPass
import Hilbert16.ZeroTargets.StepAssembly
import Hilbert16.ZeroTargets.TerminalIsolation
import Hilbert16.ZeroTargets.TransportPackage
/-
Zero subtrees: the preliminary decay package.

Mathematical names only. Downward induction on the level. At the last
level a terminal isolation at the exponent `N` normalizes the coupled value
by the last free scale and gives `exp(-N Z)` real decay. Below it, a fixed
order `N` chooses the exponent `a = N e + 1`; the finitely many earlier
children are passed in increasing order, each by its own isolation, the
induction hypothesis on its zero subtree, the weighted maximum estimate on
its coupling, the two slope regimes and the transport back to the parent
path. The isolation of the chosen exponent then gives the requested real
decay. Constants and starts are chosen separately for every member and every
order. Source: 03-separation.tex:799–806,1211–1287,1396–1407.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The weighted estimate gives both slope regimes, and the wide rectangle
turns them into the preceding-transition upgrade.
Source: 03-separation.tex:909–1058,1401–1407. -/
theorem precedingUpgrade_of_weighted {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (W : WeightedCoupledEstimate G B L)
    (hrule : A.PrecedingFreeRules p) :
    Nonempty (PrecedingTransitionUpgrade G B) :=
  Blueprint.Packages.separation_wide_rectangle_upgrade_proof G Q S B growth ratios
    (Blueprint.Packages.separation_bounded_slope_suppression_proof G Q S B growth
      ratios L W).some
    (Blueprint.Packages.separation_large_slope_central_proof G Q S B growth
      ratios L W).some
    (Blueprint.narrowing_commonStart_le_anchor L) hrule

#print axioms precedingUpgrade_of_weighted

/-- One earlier child is passed: isolate it, use the preliminary decay of
its zero subtree for its weighted estimate and upgrade, and transport the
upgrade to the parent path.
Source: 03-separation.tex:1243–1252. -/
theorem earlierChildUpgrade_of_prelim {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ} {hp : p.val + 1 < m}
    (earlier : EarlierChildrenUpgraded G c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (prelim : ∀ (I : ChildIsolation G c earlier hp)
      (B : CoupledProxyFamily I.next.coupled), PreliminaryCoupledDecay I.next.coupled B) :
    Nonempty (EarlierChildUpgrade G c) := by
  let I := (Blueprint.Packages.separation_finite_child_isolation_proof G c earlier hp).some
  let M := (isolatedChild_movedColumns_proof I).some
  let S := (Blueprint.Packages.separation_source_envelope_proof M.coupled M.control).some
  let ratios := (Blueprint.Packages.separation_source_ratios_proof M.coupled M.control S
    M.proxies M.growth).some
  let W := (Blueprint.Packages.separation_weighted_maximum_proof M.coupled M.control S
    M.proxies M.growth ratios M.columns (M.prelim (prelim I))).some
  let upgrade := (precedingUpgrade_of_weighted M.coupled M.control S M.proxies M.growth
    ratios M.columns W
    (by
      intro i hp' t ht
      cases i
      rw [M.path]
      exact (V.free_rules I.next.history).exists_freeNodeRule t)).some
  obtain ⟨B, ⟨up⟩⟩ := M.upgrade_back upgrade
  exact Blueprint.Packages.separation_child_upgrade_transport_proof I B up zero

#print axioms earlierChildUpgrade_of_prelim

/-- All finitely many earlier children are passed in increasing order.
Source: 03-separation.tex:1240–1254. -/
noncomputable def earlierChildrenUpgraded_of_zero {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} (hp : p.val + 1 < m)
    (zeroTop : CoupledSubtreeZero C p ell)
    (prelim : ∀ (c : ℝ) (_hmem : c ∈ earlierChildSet C p ell a)
      (earlierC : EarlierChildrenUpgraded G c)
      (I : ChildIsolation G c earlierC hp) (B : CoupledProxyFamily I.next.coupled),
      PreliminaryCoupledDecay I.next.coupled B) :
    EarlierChildrenUpgraded G a :=
  earlierUpgrades_of_step fun c hmem below =>
    Classical.choice (earlierChildUpgrade_of_prelim (hp := hp)
      (fun c' hc' => below c'
        ⟨hc'.1, Set.mem_Iio.mpr (lt_trans hc'.2 (Set.mem_Iio.mp hmem.2))⟩ hc'.2)
      (childZero_of_subtreeZero zeroTop c)
      (prelim c hmem _))

/-- The induction step below the last level: for each member and order,
pass the earlier children, isolate the chosen exponent and read off the
real decay. Source: 03-separation.tex:1240–1264. -/
theorem stepPrelim_of_packages {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D}
    (d : ℕ)
    (IH : ∀ (p' : Fin m), m - p'.val = d →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p' ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p' ell'),
      PreliminaryCoupledDecay G' B')
    (p : Fin m) (hd : m - p.val = d + 1) (hp : p.val + 1 < m)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {ell : Space m}
    {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (_Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (zero : CoupledSubtreeZero C p ell) :
    PreliminaryCoupledDecay G B := by
  intro i N hN
  set a := N * Real.exp 1 + 1 with ha
  have haNa : N * Real.exp 1 < a := by
    rw [ha]
    exact lt_add_one _
  have earlierC : EarlierChildrenUpgraded (selection.selected i) a :=
    earlierChildrenUpgraded_of_zero hp zero (siblingPrelim_of_depthIH d hd hp IH zero)
  let Ifin := (Blueprint.Packages.separation_finite_child_isolation_proof
    (selection.selected i) a earlierC hp).some
  have growthNext : CoupledGrowth Ifin.next.coupled := childGrowth_of_control Ifin
  have hpl : p ≤ (⟨p.val + 1, hp⟩ : Fin m) := by
    show p.val ≤ p.val + 1
    omega
  exact familyPrelim_of_isolation selection B i rfl Ifin growthNext
    (firstBand_le_any p) (C.firstBand_zero) hN haNa
    (fun s => coupledDomain_ray_eventually _ s _ _
      (firstBand_le_any _) C.firstBand_zero)
    (fun s => coupledDomain_ray_eventually _ s _ _
      (le_trans (firstBand_le_any _) hpl) C.firstBand_zero)
    (farReady_eventually Ifin)
    (growthReady_eventually Ifin growthNext)
    (fun s => roomRay_eventually _ s _ C.firstBand_zero)
    (error_le_one_eventually _)
    (fun s => roomRay_eventually _ s _ C.firstBand_zero)
    (error_le_one_eventually _)

#print axioms stepPrelim_of_packages

/-- At the last level, isolate a zero terminal child at the exponent `N`;
the last free normalizer turns the bounded terminal value into
`exp(-N Z)` real decay on each sign, and the member value follows.
Source: 03-separation.tex:1226–1238. -/
theorem terminalPrelim_of_packages {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} :
    ∀ (p : Fin m), p.val + 1 = m →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p ell'),
      PreliminaryCoupledDecay G' B' := by
  intro p last R' ι' A' E' ell' G' selection' _Q' B' zero' i N _hN
  have bnd : ∀ s : Bool, ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      ‖((selection'.selected i).coupled.packet () s).value (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * (selection'.selected i).test.path.scale p u) := by
    intro s
    let TI := (Blueprint.Packages.separation_terminal_isolation_proof
      (selection'.selected i) N last
      (earlierTerminalZero_of_subtreeZero (selection'.selected i) N zero')).some
    exact terminal_isolation_real_decay TI s N le_rfl
      (coupledDomain_ray_eventually _ s _ _ (firstBand_le_any p) C.firstBand_zero)
  exact familyPrelim_of_terminal selection' B' i rfl bnd

#print axioms terminalPrelim_of_packages

end Hilbert16.ZeroTargets

namespace Hilbert16.Blueprint.Packages

open Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Downward induction on the level for every coupled prefix with an entirely
zero subtree; the conclusion is per member and per order.
Source: 03-separation.tex:799–806,1211–1287,1396–1407. -/
theorem separation_zero_subtree_preliminary_proof
    (D : PacketData C) (V : PacketPathSupply C D) (G : CoupledFamily A E p ell)
    (selection : SelectedCoupledFamily V G) (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (zero : CoupledSubtreeZero C p ell) :
    PreliminaryCoupledDecay G B :=
  preliminary_of_depth terminalPrelim_of_packages
    (fun d IH p hd hp _R' _ι' _A' _E' _ell' _G' sel' Q' B' z' =>
      stepPrelim_of_packages d IH p hd hp sel' Q' B' z')
    selection Q B zero

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.separation_zero_subtree_preliminary_proof
