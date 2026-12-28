import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CollarUpper
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierMultiplierBudget
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildFamily
/-!
# Native later collars with a finite earlier-child budget

The finite precisions fix the ceiling before requesting the successor.
The successor is taken from the same parent prefix, so it preserves all
older joins while allowing the current collar to become more vertical.
Source: 03-separation.tex:1080–1090,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual certified successor has one permitted far threshold paying
every prescribed finite current-level multiplier on its native collars. -/
theorem leaf_native_child_collar_budget_below (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C ell R)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ceiling : ℝ) (hceiling : 0 < ceiling) (terms : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ t ∈ terms, 0 < c t) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      ε ≤ ceiling ∧ (∀ t ∈ terms, 4 * |a - t| * ε ≤ c t / 2) ∧
      ∃ (R' : PacketRequest m n k b) (shift : ℝ)
        (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
        (H : RateThreshold m),
        0 ≤ shift ∧ (leafChildRequest C ell R p a ε hε).Refines R' ∧
        LaterRequestExtension R R' ∧ S.Successor shift S' ∧
        ExpressionsKept S.family S'.family ∧ S'.Exact ∧
        D.uniform_forward_anchors.certified R' S' ∧
        SelectedLeafItems C ell R' ∧
        (∀ q, (S'.family.test q).geometry.epsilon p ≤ ε) ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
          H.Ready (S'.family.test q).path z.re → ∀ t ∈ terms,
          |a - t| * (((S'.family.test q).geometry.determination sign p).scale p z).re ≤
            (c t / 2) * (S'.family.test q).path.joinCost p z.re := by
  classical
  obtain ⟨δ, hδ, hδbudget⟩ := leaf_finite_earlier_collar_ceiling terms a c hc
  let ε := min δ ceiling
  have hε : 0 < ε := lt_min hδ hceiling
  have hbudget : ∀ t ∈ terms, 4 * |a - t| * ε ≤ c t / 2 := by
    intro t ht
    exact (mul_le_mul_of_nonneg_left (min_le_left δ ceiling) (by positivity)).trans (hδbudget t ht)
  obtain ⟨R', shift, hshift, _, href, hext, _, _, _, hitems, families⟩ :=
    first_leaf_native_child_successors C D ell S certified p a ha joins items M offset ε hε
  obtain ⟨S', hexact, _, hrel, hexpr, _, _, hcert, _, _, _, _⟩ := families shift le_rfl
  obtain ⟨H, hH, hupper⟩ := leaf_collar_scale_upper S'.family
  have heps : ∀ q, (S'.family.test q).geometry.epsilon p ≤ ε := by
    intro q
    have h := (S'.family.test q).join_epsilon_guard p
    have hrequest := href.2.2.2.2.2.1 p
    have hdemand : (leafChildRequest C ell R p a ε hε).maximumJoinEpsilon p ≤ ε := by
      simp only [leafChildRequest, ite_true]
      exact min_le_right _ _
    exact h.trans (hrequest.trans hdemand)
  refine ⟨ε, hε, min_le_right δ ceiling, hbudget, R', shift, S', H, hshift, href, hext, hrel, hexpr,
    hexact, hcert, hitems, heps, hH, ?_⟩
  intro q sign z hz hready t ht
  have hJ : 0 ≤ (S'.family.test q).path.joinCost p z.re :=
    (div_pos (Real.exp_pos _) ((S'.family.test q).geometry.rates_positive sign p z.re hz.1.1)).le
  have hu := hupper q sign p z hz hready
  have hεmul := mul_le_mul_of_nonneg_right (heps q) hJ
  have hx : (((S'.family.test q).geometry.determination sign p).scale p z).re ≤
      4 * ε * (S'.family.test q).path.joinCost p z.re := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hx (abs_nonneg (a - t))
  have hpaid := mul_le_mul_of_nonneg_right (hbudget t ht) hJ
  nlinarith

/-- The actual certified successor has one permitted far threshold paying
every prescribed finite current-level multiplier on its native collars. -/
theorem leaf_native_child_collar_budget_controlled (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C ell R)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (terms : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ t ∈ terms, 0 < c t) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      (∀ t ∈ terms, 4 * |a - t| * ε ≤ c t / 2) ∧
      ∃ (R' : PacketRequest m n k b) (shift : ℝ)
        (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
        (H : RateThreshold m),
        0 ≤ shift ∧ (leafChildRequest C ell R p a ε hε).Refines R' ∧
        LaterRequestExtension R R' ∧ S.Successor shift S' ∧
        ExpressionsKept S.family S'.family ∧ S'.Exact ∧
        D.uniform_forward_anchors.certified R' S' ∧
        SelectedLeafItems C ell R' ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
          H.Ready (S'.family.test q).path z.re → ∀ t ∈ terms,
          |a - t| * (((S'.family.test q).geometry.determination sign p).scale p z).re ≤
            (c t / 2) * (S'.family.test q).path.joinCost p z.re := by
  obtain ⟨ε, hε, _, hbudget, R', shift, S', H, hshift, href, hext, hrel,
      hexpr, hexact, hcert, hitems, _, hH, hpaid⟩ :=
    leaf_native_child_collar_budget_below C D ell S certified p a ha joins items M offset
      1 zero_lt_one terms c hc
  exact ⟨ε, hε, hbudget, R', shift, S', H, hshift, href, hext, hrel,
    hexpr, hexact, hcert, hitems, hH, hpaid⟩

/-- The actual certified successor has one permitted far threshold paying
every prescribed finite current-level multiplier on its native collars. -/
theorem leaf_native_child_collar_budget (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C ell R)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (terms : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ t ∈ terms, 0 < c t) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      (∀ t ∈ terms, 4 * |a - t| * ε ≤ c t / 2) ∧
      ∃ (R' : PacketRequest m n k b) (shift : ℝ)
        (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
        (H : RateThreshold m),
        0 ≤ shift ∧ (leafChildRequest C ell R p a ε hε).Refines R' ∧
        LaterRequestExtension R R' ∧ S.Successor shift S' ∧ S'.Exact ∧
        D.uniform_forward_anchors.certified R' S' ∧
        SelectedLeafItems C ell R' ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
          H.Ready (S'.family.test q).path z.re → ∀ t ∈ terms,
          |a - t| * (((S'.family.test q).geometry.determination sign p).scale p z).re ≤
            (c t / 2) * (S'.family.test q).path.joinCost p z.re := by
  obtain ⟨ε, hε, hbudget, R', shift, S', H, hshift, href, hext, hrel,
      _, hexact, hcert, hitems, hH, hpaid⟩ :=
    leaf_native_child_collar_budget_controlled C D ell S certified p a ha joins items M offset terms c hc
  exact ⟨ε, hε, hbudget, R', shift, S', H, hshift, href, hext, hrel,
    hexact, hcert, hitems, hH, hpaid⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
