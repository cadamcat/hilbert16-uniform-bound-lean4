import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSkeleton
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAdmissible
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialSlots
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAdmissible
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoreLift
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # A lifted store read at points that track the center anchors

The lifted anchors may select points carried forward from the center
anchors rather than center anchors themselves. Then the limits of the
center arguments at the selected points are those along the center
anchors, and the lifted store is admissible and compared with the center
store as before. Source: `05-elimination.tex:264–300,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

/-- A lifted store whose leaves are compared to the accuracy fixed by the
tree of operations of the center store is admissible at the later
anchors, if its arguments without monomials are bounded there. -/
theorem admissible_slotted_transfer (B : ℕ) : ∀ S : Skeleton, ∃ depth : ℕ,
    ∀ {count count' count'' n n' m k k' : ℕ} {σ : Fin n → Fin n'} {τF : Fin k → Fin k'},
    Function.Injective σ → Function.Injective τF →
    ∀ (ι : Fin count → Fin count') (slot : Space m → Fin count') (τ : Fin count' → Fin count'')
      (f : PacketFormula count n m k), f.skeleton = S →
    ∀ (aJ : ℕ → Space (n + k)) (bJ : Space n) (baseU : Fin count → Space (n + k) → ℝ)
      (scaleU : Space (n + k) → Space m) (slotU : Fin count' → Space (n + k) → ℝ)
      (a : ℕ → Space (n' + k')) (bW : Space n') (ρ : ℕ → ℝ) (power : ℕ)
      (slice : ℕ → Set (Space (n' + k'))) (baseW : Fin count'' → Space (n' + k') → ℝ)
      (scaleW : Space (n' + k') → Space m),
      (∀ h : PacketFormula count n m k, Admissible aJ bJ baseU scaleU h →
        BoundedNear aJ bJ (eval baseU scaleU h) → ∀ w : ℝ,
        Tendsto (fun q => eval baseU scaleU h (aJ q)) atTop (𝓝 w) →
        Tendsto (fun q => eval baseU scaleU h (select σ τF (a q))) atTop (𝓝 w)) →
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
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW transfer center hb hm
        lim unit ordinary inside bounded leaves adm
      exact ⟨H₁ hσ hτ ι slot τ f hf.1 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW
          transfer center hb (fun γ hγ => hm γ (Or.inl hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_right _ _))) adm.1,
        H₂ hσ hτ ι slot τ g hf.2 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW
            transfer center hb (fun γ hγ => hm γ (Or.inr hγ)) lim unit ordinary inside bounded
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
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW transfer center hb hm
        lim unit ordinary inside bounded leaves adm
      exact ⟨H₁ hσ hτ ι slot τ f hf.1 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW
          transfer center hb (fun γ hγ => hm γ (Or.inl hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_right _ _))) adm.1,
        H₂ hσ hτ ι slot τ g hf.2 aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW
            transfer center hb (fun γ hγ => hm γ (Or.inr hγ)) lim unit ordinary inside bounded
          (fun o A hle => leaves o A (hle.trans (Nat.le_add_left _ _))) adm.2⟩
    all_goals simp [skeleton] at hf
  | deriv S ih =>
    obtain ⟨d, H⟩ := ih
    refine ⟨d, ?_⟩
    intro count count' count'' n n' m k k' σ τF hσ hτ ι slot τ f hf
    cases f
    case deriv j f =>
      simp only [skeleton, Skeleton.deriv.injEq] at hf
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW transfer center hb hm
        lim unit ordinary inside bounded leaves adm
      exact H hσ hτ ι slot τ f hf aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW
          transfer center hb hm lim unit ordinary inside bounded leaves adm
    case freeDeriv j f =>
      simp only [skeleton, Skeleton.deriv.injEq] at hf
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW transfer center hb hm
        lim unit ordinary inside bounded leaves adm
      exact H hσ hτ ι slot τ f hf aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW
          transfer center hb hm lim unit ordinary inside bounded leaves adm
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
      intro aJ bJ baseU scaleU slotU a bW ρ power slice baseW scaleW transfer center hb hm
        lim unit ordinary inside bounded leaves adm
      have single : ∀ l, d l + o l + c l + 1 ≤ ∑ l', (d l' + o l' + c l' + 1) := fun l =>
        Finset.single_le_sum (f := fun l' => d l' + o l' + c l' + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      obtain ⟨hU, hG, hreal, hadm, hbd, z, hz, hlim⟩ := adm
      have admW : ∀ l, Admissible a bW baseW scaleW (((args l).slotMonomials ι slot).map τ σ τF
          id) :=
        fun l => H l hσ hτ ι slot τ (args l) (hsk l) aJ bJ baseU scaleU slotU a bW ρ power slice
          baseW scaleW transfer center hb (fun γ hγ => hm γ (mem_iUnion.mpr ⟨l, hγ⟩)) lim unit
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
        rw [tendsto_pi_nhds] at hv ⊢
        exact fun l => transfer (args l) (hadm l) (hbd l) _ (hv l)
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


namespace StageHistory

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}

/-- The lifted store of a center store, when the lifted anchors select
points that track the center anchors: re-indexed through the common
inputs, with its monomials read from slots. It is admissible, positive
and storable on the later chart, and close to the center store read
through the common inputs. The leaf depth and the loss of accuracy are
fixed by the tree of operations of the center store and the order. -/
theorem lifted_store_tracking (S : Skeleton) (order : ℕ) :
    ∃ depth cost loss : ℕ,
    ∀ {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
      {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
      {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
      {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
      (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
      (closureU : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU g → HU.Formed g)
      (closureW : ∀ g : PacketFormula (dW + 1) NW MW KW, Stage.wellFormed YW BW g → HW.Formed g)
      {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
      (hσ : Function.Injective σ) (hτ : Function.Injective τF) (ρm : Space MU → Space MW)
      {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
      (hfree : ∀ j, τF (freeU j) = freeW j)
      {t : ℕ → Space (NU + KU)} {s : ℕ → ℕ} (track : Tracks BU.point cU t s)
      (anchor : ∀ᶠ i in atTop, select σ τF (BW.point i) = t i)
      {ρ : ℕ → ℝ} {power : ℕ} (one : 1 ≤ power)
      (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
      (room : RoomIn BW.point ρ power (frozenSlice freeW BW.point)
        (select σ τF ⁻¹' (YU 0).core.realDomain))
      {count' : ℕ} (ι : Fin (dU + 1) → Fin count') (slot : Space MU → Fin count')
      (τ : Fin count' → Fin (dW + 1)) (slotU : Fin count' → Space (NU + KU) → ℝ)
      (f : PacketFormula (dU + 1) NU MU KU), f.skeleton = S → Stage.wellFormed YU BU f →
      (∀ l, slotU (ι l) = (YU l).value) →
      (∀ γ ∈ f.Monomials,
        slotU (slot γ) = fun x => Real.exp (-(∑ j, γ j * (YU 0).scale x j))) →
      ∀ A, cost ≤ A →
      (∀ o A', o + A' ≤ depth + A → ∀ l,
        NearIn BW.point ρ power (frozenSlice freeW BW.point) o A' (fun _ => (YW (τ l)).value)
          (fun _ => slotU l ∘ select σ τF) ∧
        GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0 (fun _ => slotU l ∘ select σ τF)) →
      ∃ (adm : Stage.wellFormed YW BW (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm))
        (ok : (HW.packet (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm)).isSome)
        (_ : ((HW.packet (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm)).get
            ok).Positive),
        Stage.canStore YW BW (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm) ok ∧
        NearIn BW.point ρ power (frozenSlice freeW BW.point) order (A - cost)
          (fun _ => HW.value (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm))
          (fun _ => HU.value f ∘ select σ τF) ∧
        GrowIn BW.point ρ power (frozenSlice freeW BW.point) order loss
          (fun _ => HU.value f ∘ select σ τF) := by
  obtain ⟨dA, HA⟩ := PacketFormula.admissible_slotted_transfer 0 S
  obtain ⟨o', cost, loss, HN⟩ := PacketFormula.near_eval_slotted_skeleton 0 S order
  refine ⟨dA + o', cost, loss, ?_⟩
  intro TU MU NU KU dU GU cU YU BU TW MW NW KW dW GW cW YW BW
    HU HW closureU closureW σ τF hσ hτ ρm k₁ freeU freeW hfree t s track anchor ρ power one lim
    unit room count' ι slot τ slotU f hf wf hb hm A hA leaves
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  let scaleAny : Space (NW + KW) → Space MU := fun _ => 0
  have hg₀ : ((f.slotMonomials ι slot).map τ σ τF id).Monomials = ∅ := by
    rw [PacketFormula.monomials_map, PacketFormula.monomials_slotMonomials]
  have inside : ∀ h : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU h →
      PacketFormula.InsideIn BW.point ρ power (frozenSlice freeW BW.point)
        (fun _ i => (YU i).value ∘ select σ τF) (fun _ => (YU 0).scale ∘ select σ τF)
        (h.map id σ τF id) := fun h wh =>
    HU.insideIn_select_tracking closureU hσ hτ freeU freeW hfree track anchor one lim unit
      room h wh
  have ordinary : ∀ (o : ℕ) (j : Fin NW), GrowIn BW.point ρ power (frozenSlice freeW BW.point)
      o 0 (fun _ x => x (Fin.castAdd KW j)) := by
    intro o j
    have conv := BW.ordinary_converges
    rw [tendsto_pi_nhds] at conv
    exact GrowIn.coordinate (Fin.castAdd KW j) (conv j) unit'
  have bounded : ∀ g' : PacketFormula (dW + 1) NW MU KW,
      PacketFormula.Admissible BW.point cW (fun i => (YW i).value) scaleAny g' →
      g'.Monomials = ∅ →
      PacketFormula.BoundedNear BW.point cW
        (PacketFormula.eval (fun i => (YW i).value) scaleAny g') := by
    intro g' adm' hg'
    have adm'' : Stage.wellFormed YW BW (g'.map id id id ρm) :=
      (PacketFormula.admissible_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm
        BW.point cW g' hg').mpr adm'
    obtain ⟨ok'', -, -⟩ := closureW _ adm''
    have bd : PacketFormula.BoundedNear BW.point cW (PacketFormula.eval (fun i => (YW i).value)
        (YW 0).scale (g'.map id id id ρm)) :=
      (HW.formula_bounded (g'.map id id id ρm) adm'' ok'' (fun γ hγ => by
        rw [PacketFormula.monomials_map_empty id id id ρm g' hg'] at hγ
        exact ((Set.mem_empty_iff_false γ).mp hγ).elim)).1
    rwa [PacketFormula.eval_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm g' hg']
      at bd
  have transfer : ∀ h : PacketFormula (dU + 1) NU MU KU,
      PacketFormula.Admissible BU.point cU (fun l => (YU l).value) (YU 0).scale h →
      PacketFormula.BoundedNear BU.point cU
        (PacketFormula.eval (fun l => (YU l).value) (YU 0).scale h) → ∀ w : ℝ,
      Tendsto (fun q => PacketFormula.eval (fun l => (YU l).value) (YU 0).scale h (BU.point q))
        atTop (𝓝 w) →
      Tendsto (fun q => PacketFormula.eval (fun l => (YU l).value) (YU 0).scale h
        (select σ τF (BW.point q))) atTop (𝓝 w) := by
    intro h adm bd w hw
    obtain ⟨ok, result, -⟩ := closureU h adm
    have pos := result.2.2.2 bd
    have dom : ∀ᶠ i in atTop, t i ∈ (YU 0).core.realDomain := by
      filter_upwards [anchor, room.centers (frozenSlice_anchor _ _) (unit.mono fun _ h => h.1)]
        with i he hi
      rw [← he]
      exact hi
    have e := HU.tendsto_value_tracking h ok pos result.1 track dom (hw.comp track.1)
    refine e.congr' ?_
    filter_upwards [anchor] with q hq
    rw [hq]
    rfl
  have adm₀ := HA hσ hτ ι slot τ f hf BU.point cU (fun l => (YU l).value) (YU 0).scale slotU
    BW.point cW ρ power (frozenSlice freeW BW.point) (fun i => (YW i).value) scaleAny transfer
    (fun i => frozenSlice_anchor freeW BW.point i) hb hm lim unit ordinary inside bounded
    (fun o A' hle l => leaves o A' (by omega) l) wf
  have adm : Stage.wellFormed YW BW (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm) :=
    (PacketFormula.admissible_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm
      BW.point cW _ hg₀).mpr adm₀
  obtain ⟨ok, -, storable⟩ := closureW _ adm
  have pos := (HW.formula_bounded _ adm ok (fun γ hγ => by
      rw [PacketFormula.monomials_map_empty id id id ρm _ hg₀] at hγ
      exact ((Set.mem_empty_iff_false γ).mp hγ).elim)).2
  obtain ⟨stored, -⟩ := storable pos
  obtain ⟨near, grow⟩ := HN hσ hτ ι slot τ f hf BW.point ρ power (frozenSlice freeW BW.point)
    (fun _ l => (YU l).value) (fun _ => (YU 0).scale) (fun _ => slotU) (fun _ i => (YW i).value)
    (fun _ => scaleAny) (fun _ l => hb l) (fun _ γ hγ => hm γ hγ) lim unit ordinary
    (inside f wf) A hA (leaves o' A (by omega))
  have e : HW.value (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm) =
      PacketFormula.eval (fun i => (YW i).value) scaleAny ((f.slotMonomials ι slot).map τ σ τF
          id) :=
    PacketFormula.eval_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm _ hg₀
  refine ⟨adm, ok, pos, stored, ?_, grow⟩
  rw [e]
  exact near

end StageHistory

#print axioms PacketFormula.admissible_slotted_transfer
#print axioms StageHistory.lifted_store_tracking

end Hilbert16.CleanRoom
