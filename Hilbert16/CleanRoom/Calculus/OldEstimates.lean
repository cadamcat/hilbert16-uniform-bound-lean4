import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.RateDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.Retest.PrefixSupport
/-! # One finite request pays all demands of a node

For finitely many old items one chooses first a budget for the old transitions and finitely many labels. For a finite set of
demands at these items one chooses then a number of derivatives, a small positive power for the raw functions and the rate, and
an order for their defects. So the labels, the transitions and their budgets do not depend on the derivatives which are asked. A
family which answers a request with these numbers has estimates with some constant; after the constant one chooses a distance.
Every point of the node beyond this distance, where the estimates hold, meets all demands of the set. This is the order in which
the requests of a list are answered.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} (clean : Bool) {sign : Bool}
  {j : Fin m}

/-- The estimates of one answered request at a point of a node: `N` derivatives, the power `δ` for the rate and the raw
functions, the order `a` for the defects of the raw functions, the budget `β` for the old transitions with truncations
just above it, the order `p` of the step between the sheets, the lower bound `c` of the Jacobian, and one constant `K`. The
raw functions are asked at the labels of `Y` and the transitions at the labels of `Z`.
Source: `04-calculus.tex:46–77,95–127,280–306`. -/
structure NodePoint.Estimates (z : NodePoint symbols A sign j) (N : ℕ) (δ a β p c K : ℝ)
    (Y Z : Finset (Source m q × FlagExponent m)) : Prop where
  outer_smooth : ∀ l, SmoothAt (fun y => z.outer y l) z.point
  outer : ∀ l s (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ N →
    ‖complexIndependentJet w (slotD s fun y => z.outer y l) z.point‖ ≤ K
  step_smooth : ∀ r, SmoothAt (z.step r) z.point
  step : ∀ r (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ N →
    ‖complexIndependentJet w (z.step r) z.point‖ ≤ K * Real.exp (-p * z.scale)
  rate_smooth : SmoothAt z.rate (z.inner z.point)
  rate : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
    ‖complexIndependentJet w z.rate (z.inner z.point)‖ ≤ K * Real.exp (δ * z.scale)
  raw_smooth : ∀ x ∈ Y, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 (j.val + 1) →
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothAt (Reading.value x.1 (prefixOf j.succ x.2) z.next) (z.between t z.point)
  raw : ∀ x ∈ Y, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 (j.val + 1) →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (Reading.value x.1 (prefixOf j.succ x.2) z.next) (z.between t z.point)‖ ≤ K * Real.exp (δ * z.scale)
  anti : ∀ x ∈ Y, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 (j.val + 1) → ∀ r,
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (wirtBar (unknownCoordinate n k r) (Reading.value x.1 (prefixOf j.succ x.2) z.next))
        (z.between t z.point)‖ ≤ K * Real.exp (-a * z.scale)
  transition : ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A clean sign x.1 j.val →
    ∃ T : Finset ℝ, z.Between clean x.1 x.2 β (max 0 β + 1) T ∧ SmoothAt (z.cutRemainder x.1 x.2 T) (z.inner z.point) ∧
      ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
        ‖complexIndependentJet w (z.cutRemainder x.1 x.2 T) (z.inner z.point)‖ ≤ K * Real.exp (-β * z.scale)
  inner_regular : c ≤ ‖zeroJacobian symbols A sign j.castSucc z.here (z.inner z.point)‖
  outer_regular : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖zeroJacobian symbols A sign j.succ z.next (z.between t z.point)‖

theorem kids_mono (s : Source m q) (ν : FlagExponent m) {B B' : ℝ} (le : B ≤ B') :
    kids symbols A clean sign j s ν B ⊆ kids symbols A clean sign j s ν B' := fun _ ha => by
  have h := (kids_finite symbols A clean sign j s ν B).mem_toFinset.mp ha
  exact (kids_finite symbols A clean sign j s ν B').mem_toFinset.mpr ⟨h.1.trans_le le, h.2⟩

/-- Later numbers of a request: more derivatives, a smaller power, a higher order of the defects. -/
abbrev Numbers : Filter (ℕ × ℝ × ℝ) := atTop ×ˢ (𝓝[>] (0 : ℝ) ×ˢ atTop)

/-- The labels of the raw functions among some items. -/
def rawLabels (t : Finset (OldItem m q)) : Finset (Source m q × FlagExponent m) := by
  classical
  exact t.biUnion fun x => match x with
    | .raw s ν => {(s, ν)}
    | .transition _ _ _ => ∅

theorem mem_rawLabels {t : Finset (OldItem m q)} {s : Source m q} {ν : FlagExponent m} (h : .raw s ν ∈ t) :
    (s, ν) ∈ rawLabels t := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_singleton_self _⟩

/-- The labels of the transitions among some items. -/
def transitionLabels (t : Finset (OldItem m q)) : Finset (Source m q × FlagExponent m) := by
  classical
  exact t.biUnion fun x => match x with
    | .raw _ _ => ∅
    | .transition s ν _ => {(s, ν)}

theorem mem_transitionLabels {t : Finset (OldItem m q)} {s : Source m q} {ν : FlagExponent m} {B : ℝ} (h : .transition s ν B ∈ t) :
    (s, ν) ∈ transitionLabels t := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_singleton_self _⟩

/-- A demand without old transitions is paid by every request with late numbers at its label, beyond a distance which follows the
constant. -/
theorem primitive_paid {gain p c : ℝ} (le : gain ≤ p) (β : ℝ) (Y Z : Finset (Source m q × FlagExponent m)) (d : Demand m n k q)
    (hd : d.Primitive) (hY : ∀ s ν, d.item = some (.raw s ν) → (s, ν) ∈ Y) :
    ∀ᶠ r in Numbers, ∀ K : ℝ, ∃ far : ℝ, ∀ z : NodePoint symbols A sign j, far ≤ z.scale →
      z.Estimates clean r.1 r.2.1 r.2.2 β p c K Y Z → z.Meets clean gain c d := by
  have length (L : ℕ) : ∀ᶠ r in Numbers, L ≤ r.1 := tendsto_fst.eventually (eventually_ge_atTop L)
  have power {ε : ℝ} (pos : 0 < ε) : ∀ᶠ r in Numbers, r.2.1 < ε :=
    (tendsto_fst.comp tendsto_snd).eventually (nhdsWithin_le_nhds (Iio_mem_nhds pos))
  have order (M : ℝ) : ∀ᶠ r in Numbers, M < r.2.2 :=
    (tendsto_snd.comp tendsto_snd).eventually (eventually_gt_atTop M)
  have weak {K M δ : ℝ} (lt : δ < -M) : ∃ far : ℝ, ∀ Λ ≥ far, K * Real.exp (δ * Λ) ≤ Real.exp (-M * Λ) := by
    have := exists_far K (M := M) (B := -δ) (by linarith)
    simpa only [neg_neg] using this
  cases d with
  | far T => exact Eventually.of_forall fun r K => ⟨T, fun z h _ => h⟩
  | outer l s w M =>
    filter_upwards [length w.length] with r hr K
    by_cases neg : M < 0
    · obtain ⟨far, hfar⟩ := exists_far K (M := M) (B := 0) neg
      refine ⟨far, fun z h E _ => ⟨E.outer_smooth l, (E.outer_smooth l).slotD s, (E.outer l s w hr).trans ?_⟩⟩
      have := hfar _ h
      rwa [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
    · exact ⟨0, fun z _ _ h => (neg h).elim⟩
  | step r' w M =>
    filter_upwards [length w.length] with r hr K
    by_cases lt : M < gain
    · obtain ⟨far, hfar⟩ := exists_far K (M := M) (B := p) (lt.trans_le le)
      exact ⟨far, fun z h E _ => ⟨E.step_smooth r', (E.step r' w hr).trans (hfar _ h)⟩⟩
    · exact ⟨0, fun z _ _ h => (lt h).elim⟩
  | rate w M =>
    by_cases neg : M < 0
    · filter_upwards [length w.length, power (neg_pos.mpr neg)] with r hr hδ K
      obtain ⟨far, hfar⟩ := weak (K := K) hδ
      exact ⟨far, fun z h E _ => ⟨E.rate_smooth, (E.rate w hr).trans (hfar _ h)⟩⟩
    · exact Eventually.of_forall fun r K => ⟨0, fun z _ _ h => (neg h).elim⟩
  | raw s ν w M =>
    by_cases neg : M < 0
    · have hY := hY s ν rfl
      filter_upwards [length w.length, power (neg_pos.mpr neg)] with r hr hδ K
      obtain ⟨far, hfar⟩ := weak (K := K) hδ
      exact ⟨far, fun z h E _ hs hν t ht => ⟨E.raw_smooth _ hY hs hν t ht, (E.raw _ hY hs hν t ht w hr).trans (hfar _ h)⟩⟩
    · exact Eventually.of_forall fun r K => ⟨0, fun z _ _ h => (neg h).elim⟩
  | anti s ν r' w M =>
    have hY := hY s ν rfl
    filter_upwards [length w.length, order M] with r hr ha K
    obtain ⟨far, hfar⟩ := exists_far K ha
    exact ⟨far, fun z h E hs hν t ht => ⟨(E.raw_smooth _ hY hs hν t ht).wirtBar _, (E.anti _ hY hs hν r' t ht w hr).trans (hfar _ h)⟩⟩
  | transition s ν B w M => exact hd.elim
  | regular => exact Eventually.of_forall fun r K => ⟨0, fun z _ E => ⟨E.inner_regular, E.outer_regular⟩⟩

/-- Finitely many such demands are paid together. -/
theorem primitives_paid {gain p c : ℝ} (le : gain ≤ p) (β : ℝ) (Y Z : Finset (Source m q × FlagExponent m))
    (X : Finset (Demand m n k q)) (hX : ∀ d ∈ X, d.Primitive ∧ ∀ s ν, d.item = some (.raw s ν) → (s, ν) ∈ Y) :
    ∀ᶠ r in Numbers, ∀ K : ℝ, ∃ far : ℝ, ∀ z : NodePoint symbols A sign j, far ≤ z.scale →
      z.Estimates clean r.1 r.2.1 r.2.2 β p c K Y Z → ∀ d ∈ X, z.Meets clean gain c d := by
  classical
  have all := (Filter.eventually_all_finset X).mpr fun d hd =>
    primitive_paid (symbols := symbols) (A := A) (sign := sign) (j := j) clean (c := c) le β Y Z d (hX d hd).1 (hX d hd).2
  filter_upwards [all] with r hr K
  choose far hfar using fun d : X => hr d.val d.property K
  obtain ⟨T, hT⟩ := (Set.finite_range far).bddAbove
  exact ⟨T, fun z h E d hd => hfar ⟨d, hd⟩ z ((hT (mem_range_self _)).trans h) E⟩

/-- The extra raw factors for a truncation all extend a transition
label at that signed band. Source: `03-separation.tex:132–147`,
`04-calculus.tex:1010–1075`. -/
def TransitionExtras (j : Fin m) (t extra : Finset (OldItem m q)) : Prop :=
  ∀ y ∈ extra, ∃ s ν B a, OldItem.transition s ν B ∈ t ∧ y = .raw s (ν + unit j a)

/-- Finitely many old items have a budget, labels for the old transitions and some further old items. Every finite set of demands at
items with these transitions is then paid by one finite request with the raw labels of the items and of the further ones and with the
labels of the transitions: a number of
derivatives, a power and an order of the defects; then a constant; then a distance. The further items do not depend on the raw items.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306`. -/
theorem request_pays_closed {gain p : ℝ} (c : ℝ) (gain0 : 0 < gain) (le : gain ≤ p) (t : Finset (OldItem m q)) :
    ∃ (β : ℝ) (extra : Finset (OldItem m q)), TransitionExtras j t extra ∧ ∀ t₁ : Finset (OldItem m q),
      (∀ s ν B, OldItem.transition s ν B ∈ t₁ → OldItem.transition s ν B ∈ t) → ∀ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within t₁) →
      ∃ (N : ℕ) (δ : ℝ) (a : ℝ), 0 < δ ∧ ∀ K : ℝ, ∃ far : ℝ, ∀ z : NodePoint symbols A sign j, z.Exact → far ≤ z.scale →
        z.Estimates clean N δ a β p c K (rawLabels (t₁ ∪ extra)) (transitionLabels t) → ∀ d ∈ X, z.Meets clean gain c d := by
  classical
  let budget : OldItem m q → ℝ := fun x => match x with
    | .transition _ _ B => B
    | _ => 0
  obtain ⟨β, hβ⟩ : ∃ β, ∀ x ∈ t, budget x ≤ β := by
    obtain ⟨β, h⟩ := (t.image budget).bddAbove
    exact ⟨β, fun x hx => h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩
  -- the labels which pay the old transitions
  have labels (x : OldItem m q) : ∃ t' : Finset (OldItem m q), TransitionExtras j {x} t' ∧ ∀ s ν B, x = .transition s ν B → Source.At (j.val + 1) s →
      ∀ {M M' : ℝ}, M < M' → M' ≤ B → ∀ N : ℕ, ∃ D : Finset (Demand m n k q), (∀ d ∈ D, d.Primitive ∧ d.Within t') ∧
        ∀ z : NodePoint symbols A sign j, z.Exact → (∀ d ∈ D, z.Meets clean gain c d) → ∀ T : Finset ℝ,
          z.Between clean s ν B (max 0 β + 1) T →
          (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
            Small (z.cutRemainder s ν T) (z.inner z.point) w M' z.scale) →
          ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
            Small (z.remainder clean s ν B) (z.inner z.point) w M z.scale := by
    cases x with
    | raw s ν => exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ e => nomatch e⟩
    | transition s ν B =>
      by_cases hs : Source.At (j.val + 1) s
      · obtain ⟨t', child, h⟩ := truncation_demands symbols A clean c gain0 hs ν B (max 0 β + 1)
        refine ⟨t', fun y hy => ?_, fun s' ν' B' e _ => ?_⟩
        · obtain ⟨a, _, rfl⟩ := child y hy
          exact ⟨s, ν, B, a, Finset.mem_singleton_self _, rfl⟩
        injection e with e1 e2 e3
        subst e1 e2 e3
        exact h
      · refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun s' ν' B' e h => ?_⟩
        injection e with e1 e2 e3
        subst e1 e2 e3
        exact (hs h).elim
  choose stage origin hstage using labels
  let Z := transitionLabels t
  refine ⟨β, t.biUnion stage, ?_, fun t₁ inT X within => ?_⟩
  · intro y hy
    obtain ⟨x, hx, here⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨s, ν, B, a, active, same⟩ := origin x y here
    exact ⟨s, ν, B, a, (Finset.mem_singleton.mp active).symm ▸ hx, same⟩
  let t' := t₁ ∪ t.biUnion stage
  let Y := rawLabels t'
  -- the demands which pay the old transitions
  have change (d : Demand m n k q) (hd : d ∈ X) : ∃ D : Finset (Demand m n k q), (∀ e ∈ D, e.Primitive ∧ e.Within t') ∧
      ∀ s ν B w M, d = .transition s ν B w M → M < B → Source.At (j.val + 1) s →
        ∀ z : NodePoint symbols A sign j, z.Exact → (∀ e ∈ D, z.Meets clean gain c e) → ∀ T : Finset ℝ,
          z.Between clean s ν B (max 0 β + 1) T →
          (∀ w' : List (ComplexDerivativeSlot ((n + q) + k)), w'.length ≤ w.length →
            Small (z.cutRemainder s ν T) (z.inner z.point) w' ((M + B) / 2) z.scale) →
          Small (z.remainder clean s ν B) (z.inner z.point) w M z.scale := by
    cases d with
    | transition s ν B w M =>
      have mem : OldItem.transition s ν B ∈ t := inT _ _ _ (within _ hd _ rfl)
      by_cases h : M < B ∧ Source.At (j.val + 1) s
      · obtain ⟨D, primitive, hD⟩ := hstage _ s ν B rfl h.2 (M := M) (M' := (M + B) / 2) (by linarith [h.1]) (by linarith [h.1]) w.length
        refine ⟨D, fun e he => ⟨(primitive e he).1, (primitive e he).2.mono fun x hx =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, mem, hx⟩)⟩, fun s' ν' B' w' M' e _ _ z exact meets T between small => ?_⟩
        injection e with e1 e2 e3 e4 e5
        subst e1 e2 e3 e4 e5
        exact hD z exact meets T between small w le_rfl
      · refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun s' ν' B' w' M' e lt hs => ?_⟩
        injection e with e1 e2 e3 e4 e5
        subst e1 e2 e3 e4 e5
        exact (h ⟨lt, hs⟩).elim
    | _ => exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ _ _ e => nomatch e⟩
  choose D primitive hD using change
  let X₀ : Finset (Demand m n k q) := X.filter (·.Primitive) ∪ X.attach.biUnion fun d => D d.val d.property
  have h₀ : ∀ d ∈ X₀, d.Primitive ∧ d.Within t' := fun d hd => by
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨mem, prim⟩ := Finset.mem_filter.mp h
      exact ⟨prim, (within d mem).mono Finset.subset_union_left⟩
    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp h
      exact primitive e.val e.property d he
  let words : Demand m n k q → ℕ := fun d => match d with
    | .transition _ _ _ w _ => w.length
    | _ => 0
  have paid := primitives_paid (symbols := symbols) (A := A) (sign := sign) (j := j) clean (c := c) le β Y Z X₀ fun d hd =>
    ⟨(h₀ d hd).1, fun s ν e => mem_rawLabels ((h₀ d hd).2 _ e)⟩
  have long : ∀ᶠ r in Numbers, X.sup words ≤ r.1 := tendsto_fst.eventually (eventually_ge_atTop _)
  have positive : ∀ᶠ r in Numbers, 0 < r.2.1 := (tendsto_fst.comp tendsto_snd).eventually self_mem_nhdsWithin
  obtain ⟨⟨N, δ, a⟩, ⟨pay, hN⟩, hδ⟩ := ((paid.and long).and positive).exists
  refine ⟨N, δ, a, hδ, fun K => ?_⟩
  obtain ⟨far₀, hfar₀⟩ := pay K
  choose far₁ hfar₁ using fun d : Demand m n k q => show ∃ T : ℝ, ∀ s ν B w M, d = .transition s ν B w M → M < B → B ≤ β →
      ∀ Λ ≥ T, K * Real.exp (-β * Λ) ≤ Real.exp (-((M + B) / 2) * Λ) from by
    cases d with
    | transition s ν B w M =>
      by_cases h : M < B ∧ B ≤ β
      · obtain ⟨T, hT⟩ := exists_far K (M := (M + B) / 2) (B := β) (by linarith [h.1, h.2])
        refine ⟨T, fun s' ν' B' w' M' e _ _ => ?_⟩
        injection e with e1 e2 e3 e4 e5
        subst e1 e2 e3 e4 e5
        exact hT
      · refine ⟨0, fun s' ν' B' w' M' e lt le => ?_⟩
        injection e with e1 e2 e3 e4 e5
        subst e1 e2 e3 e4 e5
        exact (h ⟨lt, le⟩).elim
    | _ => exact ⟨0, fun _ _ _ _ _ e => nomatch e⟩
  obtain ⟨T, hT⟩ := (X.image far₁).bddAbove
  refine ⟨max far₀ T, fun z exact distance E d hd => ?_⟩
  have base := hfar₀ z ((le_max_left _ _).trans distance) E
  by_cases h : d.Primitive
  · exact base d (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩))
  · cases d with
    | transition s ν B w M =>
      intro lt hs hν
      have item : OldItem.transition s ν B ∈ t := inT _ _ _ (within _ hd _ rfl)
      have small : B ≤ β := hβ _ item
      obtain ⟨T', between, smooth, bound⟩ := E.transition _ (mem_transitionLabels item) hs hν
      refine hD _ hd s ν B w M rfl lt hs z exact (fun e he => base e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨_, hd⟩, Finset.mem_attach _ _, he⟩))) T'
        ⟨fun a ha => between.complete a (kids_mono clean s ν small ha), between.bounded⟩ fun w' hw' => ⟨smooth, ?_⟩
      have far : T ≤ z.scale := (le_max_right _ _).trans distance
      refine (bound w' (hw'.trans ((Finset.le_sup (f := words) hd).trans hN))).trans ?_
      exact hfar₁ _ s ν B w M rfl lt small _ ((hT (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd))).trans far)
    | _ => exact (h trivial).elim

#print axioms primitives_paid
/-- Finitely many old items have a budget, labels for the old transitions and labels for the raw functions. Every finite set of
demands at these items is then paid by one finite request with these labels: a number of derivatives, a power and an order of the
defects; then a constant; then a distance.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306`. -/
theorem request_pays {gain p : ℝ} (c : ℝ) (gain0 : 0 < gain) (le : gain ≤ p) (t : Finset (OldItem m q)) :
    ∃ (β : ℝ) (Z Y : Finset (Source m q × FlagExponent m)), ∀ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within t) →
      ∃ (N : ℕ) (δ : ℝ) (a : ℝ), 0 < δ ∧ ∀ K : ℝ, ∃ far : ℝ, ∀ z : NodePoint symbols A sign j, z.Exact → far ≤ z.scale →
        z.Estimates clean N δ a β p c K Y Z → ∀ d ∈ X, z.Meets clean gain c d := by
  obtain ⟨β, extra, _, pay⟩ := request_pays_closed (symbols := symbols) (A := A) (sign := sign) (j := j) clean c gain0 le t
  exact ⟨β, transitionLabels t, rawLabels (t ∪ extra), pay t (fun _ _ _ h => h)⟩

#print axioms request_pays_closed
#print axioms request_pays

end Hilbert16.CleanRoom.Series
