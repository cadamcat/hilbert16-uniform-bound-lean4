import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Components
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.Family
import Hilbert16.Retest.PrefixSupport
/-!
# Downward induction on zero subtrees

Every fixed preliminary real order uses finitely many child transitions.
Their depth is bounded by the number of scales, while their breadth and
return times can depend on the order. The original coupling and its source
list remain fixed before applying any weighted maximum estimate.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The generic controlled coupling is realized on the selected complete
paths that admit later finite requests. Its common estimates are separate
from each path's individual future return times.
Source: 03-separation.tex:78–112,1211–1287,1335–1354. -/
structure SelectedCoupledFamily (V : PacketPathSupply C D)
    (G : CoupledFamily A E p ell) where
  selected : ι → SelectedCoupledPrefix V p ell
  request : ∀ i, (selected i).request = R
  tests : ∀ i, HEq (selected i).test (A.test i)
  values : ∀ i sign, ((selected i).coupled.packet () sign).value = (G.packet i sign).value
  lifts : ∀ i, ((selected i).evaluation ()).lift = (E i).lift

namespace SelectedCoupledFamily

/-- One selected prefix is already a family with its own finite bounds. -/
def singleton (G : SelectedCoupledPrefix V p ell) : SelectedCoupledFamily V G.coupled where
  selected := fun _ => G
  request := fun _ => rfl
  tests := by intro i; cases i; rfl
  values := by intro i sign; cases i; rfl
  lifts := by intro i; cases i; rfl

end SelectedCoupledFamily

/-- The whole terminal subtree at the current selected prefix vanishes. -/
def CoupledSubtreeZero (C : PacketCore Tag F n b) (p : Fin m) (ell : Space m) : Prop :=
  ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩

/-- Appending one exponent gives exactly the next selected prefix label. -/
theorem child_label_next_prefix (p : Fin m) (ell : Space m) (a : ℝ)
    (hp : p.val + 1 < m) :
    PacketLabel.child p (prefixCoefficients ell p) a =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ := by
  classical
  have hcoeff : Fin.snoc (prefixCoefficients ell p) a =
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩ := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.snoc_last]
      change a = Function.update ell p a p
      simp
    · intro i
      rw [Fin.snoc_castSucc]
      have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
        intro heq
        have hv : i.val = p.val := congrArg Fin.val heq
        exact (ne_of_lt i.isLt) hv
      change ell ⟨i.val, lt_trans i.isLt p.isLt⟩ =
        Function.update ell p a ⟨i.val, lt_trans i.isLt p.isLt⟩
      simp only [Function.update_of_ne hne]
  change (⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
    Fin.snoc (prefixCoefficients ell p) a⟩ : PacketLabel m) = _
  rw [hcoeff]

namespace Packages

/-- Induct downward on depth. For each requested real order insert a higher
zero child, pass its finite earlier siblings in order using deeper upgrades,
and propagate growth back to the fixed original coupled value. At terminal
depth use zero ordinary coefficients. No common constants, starts or smaller
ordinary-box return times are asserted over the preliminary orders.
Source: 03-separation.tex:799–806,1211–1287,1396–1407. -/
theorem separation_zero_subtree_preliminary
    (D : PacketData C) (V : PacketPathSupply C D) (G : CoupledFamily A E p ell)
    (selection : SelectedCoupledFamily V G) (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (zero : CoupledSubtreeZero C p ell) :
    PreliminaryCoupledDecay G B := by
  exact Hilbert16.PackageProofs.ZeroSubtreePreliminary.zero_family_preliminary
    selection.selected selection.request selection.tests selection.values B zero

/-- Read the preceding-transition upgrade on the child's actual outer raw
determination, intersect the finite selected geometric rooms, and transport
it back to the parent path with the retained lift. The resulting raw domain
covers the whole more vertical selected fringe beyond the earlier join.
Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256. -/
theorem separation_child_upgrade_transport
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp) (B : CoupledProxyFamily I.next.coupled)
    (upgrade : PrecedingTransitionUpgrade I.next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)) :
    Nonempty (EarlierChildUpgrade G a) :=
  Hilbert16.PackageProofs.ChildUpgradeTransport.separation_child_upgrade_transport_proof I B upgrade zero

end Packages

/-- Preliminary orders feed the weighted estimate with exactly its individual
constants. The two slope regimes then return the actual raw fringe upgrade.
All coupled functions, joins, sources and left columns stay fixed here. -/
theorem zero_subtree_weighted_upgrade
    (D : PacketData C) (V : PacketPathSupply C D) (G : CoupledFamily A E p ell)
    (selection : SelectedCoupledFamily V G) (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (zero : CoupledSubtreeZero C p ell)
    (positive : 0 < p.val) :
    ∃ W : WeightedCoupledEstimate G B L, Nonempty (PrecedingTransitionUpgrade G B) := by
  have preliminary :=
    Packages.separation_zero_subtree_preliminary D V G selection Q B zero
  let W := (Packages.separation_weighted_maximum G Q S B growth ratios L preliminary).some
  have hrule : A.PrecedingFreeRules p := by
    intro i hp t ht
    obtain ⟨seq, q, backstep, tuning, hnode⟩ :=
      (V.free_rules (selection.selected i).history).exists_freeNodeRule t
    have path_eq : ∀ {req₁ req₂ : PacketRequest m n k b}
        {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂},
        req₁ = req₂ → HEq t₁ t₂ → t₁.path = t₂.path := by
      intro req₁ req₂ t₁ t₂ hreq htests
      cases hreq
      exact congrArg (fun T => T.path) (eq_of_heq htests)
    have hpath : (selection.selected i).test.path = (A.test i).path :=
      path_eq (selection.request i) (selection.tests i)
    exact ⟨seq, q, backstep, tuning, hpath ▸ hnode⟩
  exact ⟨W, separation_upgrade_from_weighted G Q S B growth ratios L W hrule⟩

/-- A zero child supplies the earlier-child input of the following finite
transition, using the actual child coupling and its weighted upgrade. -/
theorem zero_child_returns_upgrade
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (S : CoupledSourceEnvelope I.next.coupled) (B : CoupledProxyFamily I.next.coupled)
    (growth : CoupledProxyGrowth I.next.coupled B)
    (ratios : CoupledSourceRatios I.next.coupled B)
    (L : CoupledLeftColumns I.next.coupled B growth)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)) :
    Nonempty (EarlierChildUpgrade G a) := by
  have next_zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p a) := by
    unfold CoupledSubtreeZero
    rw [← child_label_next_prefix p ell a hp]
    exact zero
  obtain ⟨W, upgrade⟩ := zero_subtree_weighted_upgrade D V I.next.coupled
    (SelectedCoupledFamily.singleton I.next) I.next.control S B growth ratios L next_zero
    (by change 0 < p.val + 1; omega)
  exact Packages.separation_child_upgrade_transport I B upgrade.some zero

/-- At depth zero, the source-free weighted conclusion is exact vanishing
of the supplied coupled value beyond its fixed left barrier height. -/
theorem zero_subtree_root_value
    (D : PacketData C) (V : PacketPathSupply C D) (G : CoupledFamily A E p ell)
    (selection : SelectedCoupledFamily V G) (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (L : CoupledLeftColumns G B growth) (zero : CoupledSubtreeZero C p ell)
    (root : p.val = 0) (i : ι) (z : ℂ) (hz : z ∈ B.domain i)
    (after_left : L.column i < z.re)
    (beyond_height : sSup (leftProxyHeights B i (L.column i)) < B.x i z) :
    B.value i z = 0 := by
  have preliminary :=
    Packages.separation_zero_subtree_preliminary D V G selection Q B zero
  let W := (Packages.separation_weighted_maximum G Q S B growth ratios L preliminary).some
  exact W.root_zero root i z hz after_left beyond_height

/-- Root comparison identifies the vanishing normalized value with the
actual central representative at the retained independent input and lift.
This statement assumes a supplied root coupling and does not construct one.
Source: 03-separation.tex:1211–1224,1274–1287. -/
theorem zero_root_central_value {h : V.History} (G : RootCoupling V h)
    (S : CoupledSourceEnvelope G.root.coupled) (B : CoupledProxyFamily G.root.coupled)
    (growth : CoupledProxyGrowth G.root.coupled B)
    (ratios : CoupledSourceRatios G.root.coupled B)
    (L : CoupledLeftColumns G.root.coupled B growth) (zero : C.tree.array.IsZero)
    (z : ℂ) (hz : z ∈ coupledDomain (B.narrowing ()).geometry true C.firstBand)
    (hb : z ∈ B.domain ()) (after_left : L.column () < z.re)
    (beyond_height : sSup (leftProxyHeights B () (L.column ())) < B.x () z)
    (r : RepresentativeAt C.central ((G.root.evaluation ()).lift true C.firstBand)
      (G.root.test.input z)) : r.value = 0 := by
  have subtree : CoupledSubtreeZero C C.firstBand 0 := by
    intro sign ν _
    exact zero sign ν
  have hzero := zero_subtree_root_value D V G.root.coupled
    (SelectedCoupledFamily.singleton G.root) G.root.control S B growth ratios L
    subtree C.firstBand_zero () z hb after_left beyond_height
  have hraw := B.value_on () true hz
  have hcentral := G.central_identity true z ((B.narrowing ()).coupled_subset true hz) r
  exact hcentral.symm.trans (hraw.symm.trans hzero)

#print axioms SelectedCoupledFamily.singleton
#print axioms child_label_next_prefix
#print axioms Packages.separation_zero_subtree_preliminary
#print axioms Packages.separation_child_upgrade_transport
#print axioms zero_subtree_weighted_upgrade
#print axioms zero_child_returns_upgrade
#print axioms zero_subtree_root_value
#print axioms zero_root_central_value

end Hilbert16.Blueprint
