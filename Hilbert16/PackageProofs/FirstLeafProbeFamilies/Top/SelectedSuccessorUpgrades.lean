import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ExactProxyMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorChildUpgrade
/-!
# Earlier-child records on the actual parent histories

Exact successor states restrict a single common raw upgrade. The constants
remain common; each parent's far threshold may be chosen separately.
Source: 03-separation.tex:901–907,1065–1092,1211–1287,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Equality of the actual tests supplies the same-path relation. -/
theorem probe_same_path_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') : SamePacketPath T T' := by
  cases hR
  cases eq_of_heq hT
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Successive same-path identifications retain all six physical functions. -/
theorem probe_same_path_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (h₁ : SamePacketPath T₁ T₂) (h₂ : SamePacketPath T₂ T₃) : SamePacketPath T₁ T₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

/-- The same-path relation can be read from either endpoint. -/
theorem probe_same_path_symm {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (h : SamePacketPath T T') : SamePacketPath T' T :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
    h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- One actual successor upgrade gives earlier-child records on the original
parent prefixes, keeping the same constants and the exact child histories. -/
theorem probe_selected_successor_upgrades {R R₁ : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {a : ℝ} {hp : p.val + 1 < m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁}
    {G : CoupledFamily S.family S.evaluation p ell}
    (P : SelectedCoupledFamily D.pathSupply G)
    (G₁ : CoupledFamily S₁.family S₁.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁)
    (B : CoupledProxyFamily G₁) (U : PrecedingTransitionUpgrade G₁ B)
    (shift : ℝ) (successor : S.Successor shift S₁) (exact₁ : S₁.Exact)
    (zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p a)) :
    ∃ Z : ∀ q, EarlierChildUpgrade (P.selected q) a,
      ∀ q, (Z q).constant = U.constant ∧ (Z q).precision = U.precision ∧
        (Z q).contourHistory = S₁.history q := by
  have joins : ∀ j ∈ R₁.retainedJoins, j < (⟨p.val + 1, hp⟩ : Fin m) := by
    intro j hj
    have hreq := P₁.request 0
    exact (P₁.selected 0).no_later_joins j (by
      change j ∈ (P₁.selected 0).request.retainedJoins
      rwa [hreq])
  have each (q : ℕ) : ∃ Z : EarlierChildUpgrade (P.selected q) a,
      Z.constant = U.constant ∧ Z.precision = U.precision ∧ Z.contourHistory = S₁.history q := by
    obtain ⟨M, B', U', hhist, hreq, htest, hlift, hK, hc, hmargin, hfar⟩ :=
      probe_exact_proxy_member exact₁ G₁ Q₁ joins B U q
    have hparent := probe_same_path_of_heq (P.request q) (P.tests q)
    have hchild := probe_same_path_of_heq hreq htest
    have hsame : SamePacketPath (P.selected q).test M.test :=
      probe_same_path_trans (probe_same_path_trans hparent (successor q).1)
        (probe_same_path_symm hchild)
    have hlifts : (M.evaluation ()).lift = ((P.selected q).evaluation ()).lift :=
      hlift.trans ((successor q).2.2.1.trans (P.lifts q).symm)
    have hzero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a) := by
      rw [Hilbert16.Blueprint.child_label_next_prefix p ell a hp]
      exact zero
    obtain ⟨Z, hZK, hZc, hZh⟩ := probe_successor_returns_upgrade
      (P.selected q) M hsame hlifts B' U' hzero
    exact ⟨Z, hZK.trans hK, hZc.trans hc, hZh.trans hhist⟩
  choose Z hZ using each
  exact ⟨Z, hZ⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
