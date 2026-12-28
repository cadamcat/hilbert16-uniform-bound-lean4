import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSkeleton
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LimitsAdmissible
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.MonomialSlots
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.StoreCompare
/-! # Admissibility of a lifted store

A lifted store re-indexes a center store through the common inputs and
reads its monomials from slots. Its analytic arguments are compared with
those of the center store on the later power balls, to an accuracy that
vanishes with the width. So at the later anchors they converge to the
limits of the center arguments, which lie in the domains of the analytic
operations. With bounded arguments, the lifted store is admissible. The
accuracy needed at the leaves is fixed by the tree of operations of the
center store. Source: `05-elimination.tex:264–300,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A coordinate grows with no loss on the cut power balls about anchors
whose coordinate converges. -/
theorem GrowIn.coordinate {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {order : ℕ} (q : Fin N) {v : ℝ}
    (conv : Tendsto (fun i => a i q) atTop (𝓝 v)) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order 0 (fun _ x => x q) := by
  obtain ⟨c, K, hc, hK, ev⟩ := GrowDIn.of_clm (a := a) (ρ := ρ) (power := power)
    (slice := slice) (order := order) (ContinuousLinearMap.proj q : Space N →L[ℝ] ℝ)
  have near : ∀ᶠ i in atTop, dist (a i q) v < 1 := (Metric.tendsto_nhds.mp conv) 1 one_pos
  refine ⟨min c 1, K + |v| + 2, lt_min hc one_pos, by positivity, ?_⟩
  filter_upwards [ev, near, unit] with i hi hn hu x hx
  have hpow : 0 ≤ ρ i ^ power := pow_nonneg hu.1 _
  obtain ⟨cd, der⟩ := hi x (mem_region_of_le hpow (min_le_left _ _) hx)
  refine ⟨cd, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
    have h1 : dist x (a i) < min c 1 * ρ i ^ power := hx.1
    have h2 : min c 1 * ρ i ^ power ≤ 1 :=
      (mul_le_mul (min_le_right _ _) (pow_le_one₀ hu.1 hu.2) hpow zero_le_one).trans_eq
        (one_mul 1)
    have e1 : |x q - a i q| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (dist_le_pi_dist x (a i) q) (lt_of_lt_of_le h1 h2)
    have e2 : |a i q - v| < 1 := by
      rw [← Real.dist_eq]
      exact hn
    rw [abs_lt] at e1 e2
    have hv1 := le_abs_self v
    have hv2 := neg_abs_le v
    rw [abs_le]
    constructor <;> linarith
  · have e : ‖iteratedFDeriv ℝ j (fun x : Space N => x q) x‖ * ρ i ^ 0 ≤ K := der j pos hj
    have hpos : 0 ≤ |v| + 2 := by positivity
    linarith

namespace PacketFormula

/-- A lifted store whose leaves are compared to the accuracy fixed by the
tree of operations of the center store is admissible at the later
anchors, if its arguments without monomials are bounded there. -/
theorem admissible_slotted_skeleton (B : ℕ) : ∀ S : Skeleton, ∃ depth : ℕ,
    ∀ {count count' count'' n n' m k k' : ℕ} {σ : Fin n → Fin n'} {τF : Fin k → Fin k'},
    Function.Injective σ → Function.Injective τF →
    ∀ (ι : Fin count → Fin count') (slot : Space m → Fin count') (τ : Fin count' → Fin count'')
      (f : PacketFormula count n m k), f.skeleton = S →
    ∀ (aJ : ℕ → Space (n + k)) (bJ : Space n) (baseU : Fin count → Space (n + k) → ℝ)
      (scaleU : Space (n + k) → Space m) (slotU : Fin count' → Space (n + k) → ℝ)
      (a : ℕ → Space (n' + k')) (bW : Space n') (ρ : ℕ → ℝ) (power : ℕ)
      (slice : ℕ → Set (Space (n' + k'))) (baseW : Fin count'' → Space (n' + k') → ℝ)
      (scaleW : Space (n' + k') → Space m) (s : ℕ → ℕ),
      Tendsto s atTop atTop →
      (∀ᶠ i in atTop, select σ τF (a i) = aJ (s i)) →
      (∀ i, a i ∈ slice i) →
      (∀ l, slotU (ι l) = baseU l) →
      (∀ γ ∈ f.Monomials, slotU (slot γ) = fun x => Real.exp (-(∑ j, γ j * scaleU x j))) →
      Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
      (∀ (order : ℕ) (j : Fin n'),
        GrowIn a ρ power slice order B (fun _ x => x (Fin.castAdd k' j))) →
      (∀ h : PacketFormula count n m k, Admissible aJ bJ baseU scaleU h →
        InsideIn a ρ power slice (fun _ l => baseU l ∘ select σ τF)
          (fun _ => scaleU ∘ select σ τF) (h.map id σ τF id)) →
      (∀ g : PacketFormula count'' n' m k', Admissible a bW baseW scaleW g →
        g.Monomials = ∅ → BoundedNear a bW (eval baseW scaleW g)) →
      (∀ order' A, order' + A ≤ depth → ∀ l,
        NearIn a ρ power slice order' A (fun _ => baseW (τ l)) (fun _ => slotU l ∘ select σ τF) ∧
        GrowIn a ρ power slice order' B (fun _ => slotU l ∘ select σ τF)) →
      Admissible aJ bJ baseU scaleU f →
      Admissible a bW baseW scaleW ((f.slotMonomials ι slot).map τ σ τF id) := by
  intro S
  induction S with
  | leaf =>
    refine ⟨0, ?_⟩
    intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf
    cases f
    case base l => intros; exact trivial
    case ordinary j => intros; exact trivial
    case const c => intros; exact trivial
    case monomial γ => intros; exact trivial
    all_goals simp [skeleton] at hf
  | add S₁ S₂ ih₁ ih₂ =>
    obtain ⟨d₁, H₁⟩ := ih₁
    obtain ⟨d₂, H₂⟩ := ih₂
    refine ⟨d₁ + d₂, ?_⟩
    intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf
    cases f
    case add f g =>
      simp only [skeleton, Skeleton.add.injEq] at hf
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s hs anchor center hb hm
        lim unit ordinary inside bounded leaves adm
      exact ⟨H₁ hσ hτ ι slot τ f hf.1 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s
          hs anchor center hb (fun γ hγ => hm γ (Or.inl hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_right _ _))) adm.1,
        H₂ hσ hτ ι slot τ g hf.2 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s
          hs anchor center hb (fun γ hγ => hm γ (Or.inr hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_left _ _))) adm.2⟩
    all_goals simp [skeleton] at hf
  | mul S₁ S₂ ih₁ ih₂ =>
    obtain ⟨d₁, H₁⟩ := ih₁
    obtain ⟨d₂, H₂⟩ := ih₂
    refine ⟨d₁ + d₂, ?_⟩
    intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf
    cases f
    case mul f g =>
      simp only [skeleton, Skeleton.mul.injEq] at hf
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s hs anchor center hb hm
        lim unit ordinary inside bounded leaves adm
      exact ⟨H₁ hσ hτ ι slot τ f hf.1 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s
          hs anchor center hb (fun γ hγ => hm γ (Or.inl hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_right _ _))) adm.1,
        H₂ hσ hτ ι slot τ g hf.2 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s
          hs anchor center hb (fun γ hγ => hm γ (Or.inr hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_left _ _))) adm.2⟩
    all_goals simp [skeleton] at hf
  | deriv S ih =>
    obtain ⟨d, H⟩ := ih
    refine ⟨d, ?_⟩
    intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf
    cases f
    case deriv j f =>
      simp only [skeleton, Skeleton.deriv.injEq] at hf
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s hs anchor center hb hm
        lim unit ordinary inside bounded leaves adm
      exact H hσ hτ ι slot τ f hf aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s
        hs anchor center hb hm lim unit ordinary inside bounded leaves adm
    case freeDeriv j f =>
      simp only [skeleton, Skeleton.deriv.injEq] at hf
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s hs anchor center hb hm
        lim unit ordinary inside bounded leaves adm
      exact H hσ hτ ι slot τ f hf aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW s
        hs anchor center hb hm lim unit ordinary inside bounded leaves adm
    all_goals simp [skeleton] at hf
  | analytic s Sargs ih =>
    choose d H using ih
    choose o c lo N using fun l => near_eval_slotted_skeleton B (Sargs l) 0
    refine ⟨∑ l, (d l + o l + c l + 1), ?_⟩
    intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf
    cases f
    case analytic s' G U args =>
      simp only [skeleton, Skeleton.analytic.injEq] at hf
      obtain ⟨rfl, hargs'⟩ := hf
      have hsk : ∀ l, (args l).skeleton = Sargs l := fun l => congrFun (eq_of_heq hargs') l
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW t ht anchor center hb hm
        lim unit ordinary inside bounded leaves adm
      have single : ∀ l, d l + o l + c l + 1 ≤ ∑ l', (d l' + o l' + c l' + 1) := fun l =>
        Finset.single_le_sum (f := fun l' => d l' + o l' + c l' + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      obtain ⟨hU, hG, hreal, hadm, -, z, hz, hlim⟩ := adm
      have admW : ∀ l, Admissible a bW baseW scaleW (((args l).slotMonomials ι slot).map τ σ τF id) :=
        fun l => H l hσ hτ ι slot τ (args l) (hsk l) aJ bJ baseU scaleU slotU a bW ρ power slice
          baseW scaleW t ht anchor center hb (fun γ hγ => hm γ (mem_iUnion.mpr ⟨l, hγ⟩)) lim unit
          ordinary inside bounded
          (fun o' A hle => leaves o' A (hle.trans ((Nat.le_add_right _ _).trans
            ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (single l))))))
          (hadm l)
      have monoW : ∀ l, (((args l).slotMonomials ι slot).map τ σ τF id).Monomials = ∅ := fun l => by
        rw [monomials_map, monomials_slotMonomials]
      have close : ∀ l, Tendsto (fun q => eval baseW scaleW (((args l).slotMonomials ι slot).map
          τ σ τF id) (a q) - eval baseU scaleU (args l) (select σ τF (a q))) atTop (𝓝 0) := by
        intro l
        have hdl : o l + (c l + 1) ≤ ∑ l', (d l' + o l' + c l' + 1) := by
          have := single l
          omega
        obtain ⟨near, -⟩ := N l hσ hτ ι slot τ (args l) (hsk l) a ρ power slice (fun _ => baseU)
          (fun _ => scaleU) (fun _ => slotU) (fun _ => baseW) (fun _ => scaleW)
          (fun _ l' => hb l') (fun _ γ hγ => hm γ (mem_iUnion.mpr ⟨l, hγ⟩)) lim unit ordinary
          (inside (args l) (hadm l)) (c l + 1) (Nat.le_succ _) (leaves (o l) (c l + 1) hdl)
        rw [Nat.add_sub_cancel_left] at near
        obtain ⟨cc, K, hcc, hK, ev⟩ := near
        refine squeeze_zero_norm' ?_ (by simpa using lim.const_mul K)
        filter_upwards [ev, unit] with q hq hu
        have mem : a q ∈ region a ρ power slice cc q :=
          ⟨mem_ball_self (mul_pos hcc (pow_pos hu.1 _)), center q⟩
        have e := (hq (a q) mem).2.2 0 le_rfl
        rw [norm_iteratedFDeriv_zero, pow_one] at e
        exact e
      obtain ⟨hre, hv⟩ := real_limit (v := fun q l => eval baseU scaleU (args l) (aJ q)) hlim
      have limJ : Tendsto (fun q l => eval baseU scaleU (args l) (select σ τF (a q))) atTop
          (𝓝 fun l => (z l).re) := by
        refine (hv.comp ht).congr' ?_
        filter_upwards [anchor] with q hq
        funext l
        simp only [Function.comp_apply, hq]
      have limW : Tendsto (fun q l => eval baseW scaleW (((args l).slotMonomials ι slot).map
          τ σ τF id) (a q)) atTop (𝓝 fun l => (z l).re) := by
        rw [tendsto_pi_nhds] at limJ ⊢
        intro l
        have e := (limJ l).add (close l)
        rw [add_zero] at e
        refine e.congr fun q => ?_
        ring
      refine ⟨hU, hG, hreal, admW, fun l => bounded _ (admW l) (monoW l), z, hz, ?_⟩
      rw [← hre]
      exact tendsto_pi_nhds.mpr fun l =>
        (Complex.continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.mp limW) l)
    all_goals simp [skeleton] at hf

end PacketFormula

#print axioms GrowIn.coordinate
#print axioms PacketFormula.admissible_slotted_skeleton

end Hilbert16.CleanRoom
