import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Uniform earlier-child upgrades from member upgrades with common data

Member upgrades of one earlier child whose constants and precisions are bounded in common, whose
contour states are the members of the next family and whose selected collars are the narrowings of
one proxy family with common narrowing controls, together with one family threshold that makes every
member's far threshold ready, form a uniform earlier-child upgrade. The common lower bound of the
selected collar parameters at the bands `i ≤ p` is the least `ε` of the next family: the narrowing is
at level `p + 1`, so it keeps the member's parameters below it (`inner_epsilon`), and these are the
family's (`epsilon_fixed`).
Source: 03-separation.tex:901–907,1065–1092,1243–1256,1336–1427 (1358–1360).
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem commonStart_of_contour {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') :
    T.geometry.commonStart = T'.geometry.commonStart := by
  cases hR
  cases eq_of_heq hT
  rfl

/-- Member upgrades with common constants, contours in the next family and selected collars from one
proxy family with common narrowing controls form a uniform earlier-child upgrade.
Source: 03-separation.tex:901–907,1065–1092,1243–1256,1336–1427. -/
theorem uniform_child_upgrade_of_members {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (hB : ProxyNarrowingControls B)
    (U : ∀ q, EarlierChildUpgrade (P.member q) c) (K κ : ℝ) (hκ : 0 < κ)
    (hconstant : ∀ q, (U q).constant ≤ K) (hprecision : ∀ q, κ ≤ (U q).precision)
    (hcontour : ∀ q, (U q).contourHistory = P'.source.history q)
    (hepsilon : ∀ q, (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon)
    (herror : ∀ q, (U q).selected.geometry.error = (B.narrowing q).geometry.error)
    (hbound : ∀ q, (U q).selected.geometry.constant = (B.narrowing q).geometry.constant)
    (hweight : ∀ q, (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight)
    (hpolylog : ∀ q,
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower)
    (hbuffer : ∀ q, (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower)
    (far : RateThreshold m) (hgate : familyGate P.source.family far)
    (hready : ∀ q u, far.Ready (P.source.family.test q).path u →
      (U q).far.threshold.Ready (P.member q).test.path u) :
    ∃ Uc : UniformChildUpgrade P c, ∀ q, Uc.upgrade q = U q := by
  rcases hB with ⟨e, K', N, Nb, h⟩
  have hp_lt : p < ⟨p.val + 1, hp⟩ := Nat.lt_succ_self p.val
  have hmem : (p : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
  have hpos : (0 : ℝ) < Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon :=
    (Finset.lt_inf'_iff ⟨p, hmem⟩).2 fun j _ => P'.source.geometry.epsilon_positive j
  have hle_p (q : ℕ) :
      Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon p := by
    rw [congr_fun (hepsilon q) p]
    rw [(B.narrowing q).inner_epsilon p hp_lt]
    rw [P'.source.geometry.epsilon_fixed q p]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_univ p)
  have hle_inner (q : ℕ) (i : Fin m) (hi : i < p) :
      Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon i := by
    rw [congr_fun (hepsilon q) i]
    rw [(B.narrowing q).inner_epsilon i (hi.trans hp_lt)]
    rw [P'.source.geometry.epsilon_fixed q i]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_univ i)
  refine ⟨{
    upgrade := U
    constant := K
    constant_bound := hconstant
    precision := κ
    precision_positive := hκ
    precision_bound := hprecision
    epsilon := Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon
    epsilon_positive := hpos
    epsilon_bound := hle_p
    epsilon_inner := hle_inner
    far := far
    far_gate := hgate
    far_ready := hready
    contourRequest := P'.request
    contour := P'.source.family
    contour_request := fun q => by
      rw [hcontour q, P'.source.request q]
    contour_test := fun q => by
      rw [hcontour q]
      exact P'.source.tests q
    selectedError := e
    selected_error := fun q u hu => by
      have hstart := (commonStart_le_narrowing _ _ (U q).selected).trans_lt hu
      rw [hcontour q, commonStart_of_contour (P'.source.request q) (P'.source.tests q)] at hstart
      rw [herror q]
      exact (h q).1 u ((P'.source.family.test q).cut_lt_of_commonStart_lt hstart).le
    selectedBound := max K' B.sideWeight
    selected_bound := fun q => by
      rw [hbound q]
      exact le_trans (h q).2.1 (le_max_left K' B.sideWeight)
    selected_weight := fun q => by
      rw [hweight q]
      exact le_trans (B.side_weight_bound q) (le_max_right K' B.sideWeight)
    selectedPolylog := N
    selected_polylog := fun q => by
      rw [hpolylog q]
      exact (h q).2.2.1
    selectedBuffer := Nb
    selected_buffer := fun q => by
      rw [hbuffer q]
      exact (h q).2.2.2
  }, fun _ => rfl⟩

end Hilbert16.Separation
