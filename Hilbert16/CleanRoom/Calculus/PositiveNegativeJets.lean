import Mathlib.Data.Nat.Nth
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The jets of the deleted children along the subwords, from the derivative chain at one exponent

The deleted children of one configuration decay at a rate `c₀` along the subwords of its words
(`CoreConfiguration.ChildDecayAt`) when, along every sequence of its points before the last band at one side and
band, the derivative chain of the packet has the premises of the decay at one exponent
(`DerivativeChain.DecayAlongAt`) at the scale of the join cost, with the decay exponent `A` and the growth exponent
`G` of the symbol jets (`CoreConfiguration.NegativeChainAt`, named premise): then `c₀ ≤ A - L G` serves, `L` the
bound of the lengths of the words (`CoreConfiguration.childDecayAt_of_chainAt`). Eventually along the points they lie
in the domains of the children of their transitions, since the response covers the child domains of the plan at the
targets of a common far threshold (`CoreConfiguration.eventually_child_domains`). The proof extracts a subsequence
with one transition and one word (`exists_strictMono_eq_of_finite`), reads each deleted child and each subword
through the decay at one exponent (`DerivativeChain.decayAt_negative`) at the label of the child, which is
reachable, first-negative and within every cap, and takes one constant for the finitely many children and subwords.
Source: `04-calculus.tex:494–537`, the induction on the derivative order `04-calculus.tex:513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- A sequence with values in a finite set has a constant subsequence. -/
theorem exists_strictMono_eq_of_finite {β : Type} {s : Set β} (hs : s.Finite) (f : ℕ → β) (hf : ∀ q, f q ∈ s) :
    ∃ y : β, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q, f (ψ q) = y := by
  have : Finite s := hs.to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun q : ℕ => (⟨f q, hf q⟩ : s))
  have hinf : {q : ℕ | (⟨f q, hf q⟩ : s) = y}.Infinite := Set.infinite_coe_iff.mp hy
  refine ⟨y.val, Nat.nth (fun q : ℕ => (⟨f q, hf q⟩ : s) = y), Nat.nth_strictMono hinf, fun q => ?_⟩
  have h : (⟨f (Nat.nth (fun q : ℕ => (⟨f q, hf q⟩ : s) = y) q), hf _⟩ : s) = y := Nat.nth_mem_of_infinite hinf q
  exact congrArg Subtype.val h

/-- Finitely many eventual bounds against one nonnegative sequence give one constant. -/
theorem exists_bound_eventually_finset {ι : Type} (S : Finset ι) (f : ι → ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q)
    (h : ∀ i ∈ S, ∃ M : ℝ, ∀ᶠ q in atTop, f i q ≤ M * g q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, ∀ i ∈ S, f i q ≤ K * g q := by
  classical
  choose! M hM using h
  refine ⟨1 + ∑ i ∈ S, |M i|, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => abs_nonneg _), ?_⟩
  rw [Filter.eventually_all_finset]
  intro i hi
  refine (hM i hi).mono fun q hq => hq.trans (mul_le_mul_of_nonneg_right ?_ (hg q))
  have hle : |M i| ≤ ∑ x ∈ S, |M x| := Finset.single_le_sum (f := fun x => |M x|) (fun x _ => abs_nonneg _) hi
  linarith [le_abs_self (M i)]

/-- The child label at a zero prefix does not depend on how the band and the prefix are named. -/
theorem child_eq_zero_of {j' j : Fin m} (π : Space j'.val) (hb : j' = j) (hz : π = 0) (a : ℝ) :
    PacketLabel.child j' π a = PacketLabel.child j 0 a := by
  subst hb
  subst hz
  rfl

/-- A negative child of a zero prefix is first-negative. -/
theorem firstNegative_snoc_zero {d : ℕ} {a : ℝ} (ha : a < 0) :
    FirstNegative (Fin.snoc (0 : Space d) a : Space (d + 1)) := by
  refine ⟨Fin.last d, fun i hi => ?_, by rw [Fin.snoc_last]; exact ha⟩
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
  rw [Fin.snoc_castSucc]
  rfl

/-- A nonpositive child of a zero prefix is within every nonnegative cap. -/
theorem coordsLE_snoc_zero {d : ℕ} {B a : ℝ} (hB : 0 ≤ B) (ha : a ≤ 0) :
    CoordsLE B (Fin.snoc (0 : Space d) a : Space (d + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact ha.trans hB
  | cast i' => rw [Fin.snoc_castSucc]; exact hB

namespace CoreConfiguration

/-- Along every sequence of points of a configuration ready at the levels `q`, eventually the points lie in the
domains of all the children of their transitions: the response covers the child domains of the plan at the targets
of a common far threshold, and the levels pass that threshold. Source: `04-calculus.tex:40–77,101–109`. -/
theorem eventually_child_domains (c : CoreConfiguration D continuation room words) (p : ℕ → c.Point)
    (targets : ∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) :
    ∀ᶠ q in atTop, ∀ a ∈ ((D.plan c.Q).truncation (p q).t (p q).ht).terms,
      (p q).z ∈ (c.O.evaluation (p q).i).domain (p q).t.sign
        (PacketLabel.child (p q).t.band (p q).t.prefixValues a) := by
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := far') common'
  refine (eventually_ge_atTop ⌈q₁⌉₊).mono fun q hq a term => ?_
  have hqr : q₁ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have fwd : ForwardTarget c.A far' (p q).i (p q).z :=
    ⟨(targets q).1, (targets q).2.1, hq₁ q hqr _ _ (targets q).2.2⟩
  exact (cover (p q).i (p q).z fwd).1 _ _ (Or.inr ⟨_, (D.plan c.Q).child_use (p q).t (p q).ht a term, rfl, rfl, rfl,
    Or.inr (Or.inl ⟨rfl, rfl⟩), (p q).hz⟩)

/-- The decay of the derivative chain at the points of a configuration (named premise): along every sequence of its
points before the last band at one side and one band, ready at the levels `q` and with join costs at least `q`, the
derivative chain has, at the lifts of the band and the inputs of the response's members, the premises of the decay at
the exponent `A` with the growth exponent `G`, at the scale of the join cost, for the words up to the bound of the
lengths of the words of the request. Source: `04-calculus.tex:494–537`. -/
def NegativeChainAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (A G : ℝ) : Prop :=
  ∀ (p : ℕ → c.Point) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
    (∀ q, (p q).t.sign = sign ∧ (p q).t.band = j) →
    (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
    Dc.DecayAlongAt (OwningSymbols.wordBound c.request') A G sign ⟨j.val + 1, by omega⟩
      (fun q => (c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩)
      (fun q => (c.O.family.test (p q).i).input (p q).z) (fun q => c.joinAt (p q))

/-- The decay of the derivative chain at the points of a configuration (named premise): along every sequence of its
selected points before the last band at one side and one band, ready at the levels `q` and with join costs at least `q`, the
derivative chain has, at the lifts of the band and the inputs of the response's members, the premises of the decay at
the exponent `A` with the growth exponent `G`, at the scale of the join cost, for the words up to the bound of the
lengths of the words of the request. Source: `04-calculus.tex:494–537`. -/
def NegativeChainAtOn (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (A G : ℝ) (selected : c.Point → Prop) : Prop :=
  ∀ (p : ℕ → c.Point) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
    (∀ q, (p q).t.sign = sign ∧ (p q).t.band = j) →
    (∀ q, selected (p q)) →
    (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
    Dc.DecayAlongAt (OwningSymbols.wordBound c.request') A G sign ⟨j.val + 1, by omega⟩
      (fun q => (c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩)
      (fun q => (c.O.family.test (p q).i).input (p q).z) (fun q => c.joinAt (p q))

/-- It suffices to read original raw jets at the negative children of the
actual zero-prefix truncation. Source: `04-calculus.tex:494–537`. -/
theorem childDecayAt_of_negativeChildGermJets_on (c : CoreConfiguration D continuation room words)
    {c₀ : ℝ} {selected : c.Point → Prop}
    (read : ∀ (p : ℕ → c.Point) (t₀ : TransitionRequest m) (ht₀ : t₀ ∈ (D.plan c.Q).working.transitions),
      (∀ q, (p q).t = t₀) → t₀.prefixValues = 0 →
      ∀ (w₀ : List (ComplexDerivativeSlot (n + k))), w₀ ∈ c.request'.derivatives →
      (∀ q, (p q).word = w₀) →
      ∀ hj : t₀.band.val + 1 < m, (∀ q, selected (p q)) →
      (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
      (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
      ∀ a ∈ ((D.plan c.Q).truncation t₀ ht₀).terms, a < 0 →
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist w₀ →
        DecayAt c₀ (fun q => germJet (C.raw t₀.sign (PacketLabel.child t₀.band 0 a))
          ((c.O.evaluation (p q).i).lift t₀.sign ⟨t₀.band.val + 1, hj⟩)
          ((c.O.family.test (p q).i).input (p q).z) u) (fun q => c.joinAt (p q))) :
    c.ChildDecayAtOn c₀ selected := by
  classical
  intro p nonlast selectedP targets joins
  -- one transition and one word along a subsequence
  obtain ⟨⟨t₀, w₀⟩, ψ, hψ, hconst⟩ := exists_strictMono_eq_of_finite
    (Finset.finite_toSet ((D.plan c.Q).working.transitions.toFinset ×ˢ c.request'.derivatives))
    (fun q => ((p q).t, (p q).word))
    (fun q => Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (p q).ht, (p q).hword⟩))
  have ht : ∀ q, (p (ψ q)).t = t₀ := fun q => congrArg Prod.fst (hconst q)
  have hw : ∀ q, (p (ψ q)).word = w₀ := fun q => congrArg Prod.snd (hconst q)
  have ht₀ : t₀ ∈ (D.plan c.Q).working.transitions := ht 0 ▸ (p (ψ 0)).ht
  have hw₀ : w₀ ∈ c.request'.derivatives := hw 0 ▸ (p (ψ 0)).hword
  have hzero₀ : t₀.prefixValues = 0 := ht 0 ▸ (p (ψ 0)).zero
  have hj : t₀.band.val + 1 < m := ht 0 ▸ nonlast (ψ 0)
  have hsb : ∀ q, (p (ψ q)).t.sign = t₀.sign ∧ (p (ψ q)).t.band = t₀.band := fun q => by rw [ht q]; exact ⟨rfl, rfl⟩
  have targets' : ∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p (ψ q)).i
      (p (ψ q)).z := fun q => (targets (ψ q)).level_mono (by exact_mod_cast hψ.id_le q)
  have joins' : ∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p (ψ q)) :=
    fun q => le_trans (by exact_mod_cast hψ.id_le q) (joins (ψ q))
  have domains := c.eventually_child_domains (fun q => p (ψ q)) targets'
  have htr : ∀ q, ((D.plan c.Q).truncation (p (ψ q)).t (p (ψ q)).ht).terms =
      ((D.plan c.Q).truncation t₀ ht₀).terms := by
    have gen : ∀ (t : TransitionRequest m) (h : t ∈ (D.plan c.Q).working.transitions), t = t₀ →
        ((D.plan c.Q).truncation t h).terms = ((D.plan c.Q).truncation t₀ ht₀).terms := by
      rintro t h rfl
      rfl
    exact fun q => gen _ _ (ht q)
  -- each deleted child and each subword
  set S : Finset (ℝ × List (ComplexDerivativeSlot (n + k))) :=
    (((D.plan c.Q).truncation t₀ ht₀).terms.filter (· < 0)) ×ˢ w₀.sublists.toFinset with hS
  have key : ∀ x ∈ S, ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖germJet (C.raw t₀.sign (PacketLabel.child t₀.band 0 x.1))
          ((c.O.evaluation (p (ψ q)).i).lift t₀.sign ⟨t₀.band.val + 1, hj⟩)
          ((c.O.family.test (p (ψ q)).i).input (p (ψ q)).z) x.2‖ ≤
        M * Real.exp (-c₀ * c.joinAt (p (ψ q))) := by
    rintro ⟨a, u⟩ hx
    simp only [hS, Finset.mem_product, Finset.mem_filter, List.mem_toFinset, List.mem_sublists] at hx
    obtain ⟨⟨ha, hneg⟩, hsub⟩ := hx
    exact read (fun q => p (ψ q)) t₀ ht₀ ht hzero₀ w₀ hw₀ hw hj (fun q => selectedP (ψ q))
      targets' joins' a ha hneg u hsub
  obtain ⟨K, hK, hall⟩ := exists_bound_eventually_finset S _ (fun q => Real.exp (-c₀ * c.joinAt (p (ψ q))))
    (fun q => (Real.exp_pos _).le) key
  refine ⟨ψ, hψ, K, hK, ?_⟩
  filter_upwards [hall, domains] with q hq hdomq
  intro a ha hneg u hu
  have hdom : (p (ψ q)).z ∈ (c.O.evaluation (p (ψ q)).i).domain t₀.sign (PacketLabel.child t₀.band 0 a) := by
    have h := hdomq a ha
    rwa [child_eq_zero_of _ (hsb q).2 (p (ψ q)).zero a, (hsb q).1] at h
  have hmem : (a, u) ∈ S := by
    simp only [hS, Finset.mem_product, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
    exact ⟨⟨htr q ▸ ha, hneg⟩, hw q ▸ hu⟩
  have hbound := hq (a, u) hmem
  rw [child_eq_zero_of _ (hsb q).2 (p (ψ q)).zero a, (hsb q).1]
  rw [evaluation_jet_eq_germJet _ hdom u]
  have hlift : ((c.O.evaluation (p (ψ q)).i).raw t₀.sign (PacketLabel.child t₀.band 0 a)).lift =
      (c.O.evaluation (p (ψ q)).i).lift t₀.sign ⟨t₀.band.val + 1, hj⟩ :=
    (c.O.evaluation (p (ψ q)).i).raw_lift t₀.sign ⟨t₀.band.val + 1, hj⟩ _
  rw [hlift]
  exact hbound

/-- The deleted children of a configuration of a packet pruned at its zero prefixes decay at the rate `c₀` along the
subwords of its words when the derivative chain has the premises of the decay at the exponent `A` with the growth
exponent `G ≥ 0` at its points and `c₀ ≤ A - L G`, `L` the bound of the lengths of the words.
Source: `04-calculus.tex:494–537`. -/
theorem childDecayAt_of_chainAt_on (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (pruned : ZeroPrefixPruned C) {A G c₀ : ℝ} (hG : 0 ≤ G)
    (hc₀ : c₀ ≤ A - (OwningSymbols.wordBound c.request' : ℝ) * G)
    {selected : c.Point → Prop} (chain : c.NegativeChainAtOn Dc A G selected) : c.ChildDecayAtOn c₀ selected := by
  apply c.childDecayAt_of_negativeChildGermJets_on
  intro p t₀ ht₀ ht hzero₀ w₀ hw₀ _ hj selectedP targets joins a ha hneg u hsub
  have hu : u.length ≤ OwningSymbols.wordBound c.request' :=
    hsub.length_le.trans (Finset.le_sup (f := List.length) hw₀)
  have hsb : ∀ q, (p q).t.sign = t₀.sign ∧ (p q).t.band = t₀.band := fun q => by
    rw [ht q]
    exact ⟨rfl, rfl⟩
  have along := chain p t₀.sign t₀.band hj hsb selectedP targets joins
  have hZ : ∀ᶠ q in atTop, 0 ≤ c.joinAt (p q) :=
    Filter.Eventually.of_forall fun q => le_trans (Nat.cast_nonneg q) (joins q)
  have hachild : a ∈ C.tree.children t₀.sign t₀.band 0 := by
    have h := ((((D.plan c.Q).truncation t₀ ht₀).exact_terms a).mp ha).1
    rw [hzero₀] at h
    exact h
  have hreach : reachableRawPrefix C.tree t₀.sign (Nat.succ_le_of_lt t₀.band.isLt)
      (Fin.snoc (0 : Space t₀.band.val) a : Space (t₀.band.val + 1)) :=
    (reachableRawPrefix_snoc_iff C.tree t₀.sign t₀.band 0 a _).mpr ⟨pruned t₀.sign t₀.band a hachild, hachild⟩
  have hdec := Dc.decayAt_negative (OwningSymbols.wordBound c.request') t₀.sign ⟨t₀.band.val + 1, by omega⟩
    (fun q => (c.O.evaluation (p q).i).lift t₀.sign ⟨t₀.band.val + 1, hj⟩)
    (fun q => (c.O.family.test (p q).i).input (p q).z) (fun q => c.joinAt (p q)) hG hZ
    along.1 along.2.1 along.2.2 u [] (Fin.snoc (0 : Space t₀.band.val) a) (by simpa using hu)
    (by rw [Dc.empty]; exact hreach) (firstNegative_snoc_zero hneg)
    (coordsLE_snoc_zero (Dc.readCap_nonneg _ _) hneg.le)
  rw [Dc.empty] at hdec
  have hcu : c₀ ≤ A - (u.length : ℝ) * G := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (u.length : ℝ) ≤ OwningSymbols.wordBound c.request') hG
    linarith
  exact hdec.mono hcu hZ

/-- The deleted children of a configuration of a packet pruned at its zero prefixes decay at the rate `c₀` along the
subwords of its words when the derivative chain has the premises of the decay at the exponent `A` with the growth
exponent `G ≥ 0` at its points and `c₀ ≤ A - L G`, `L` the bound of the lengths of the words.
Source: `04-calculus.tex:494–537`. -/
theorem childDecayAt_of_chainAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (pruned : ZeroPrefixPruned C) {A G c₀ : ℝ} (hG : 0 ≤ G)
    (hc₀ : c₀ ≤ A - (OwningSymbols.wordBound c.request' : ℝ) * G)
    (chain : c.NegativeChainAt Dc A G) : c.ChildDecayAt c₀ := by
  intro p nonlast targets joins
  exact c.childDecayAt_of_chainAt_on Dc pruned hG hc₀
    (selected := fun _ => True) (fun seq sign j hj band _ => chain seq sign j hj band)
    p nonlast (fun _ => trivial) targets joins

end CoreConfiguration

#print axioms exists_strictMono_eq_of_finite
#print axioms exists_bound_eventually_finset
#print axioms CoreConfiguration.eventually_child_domains
#print axioms CoreConfiguration.NegativeChainAt
#print axioms CoreConfiguration.childDecayAt_of_negativeChildGermJets_on
#print axioms CoreConfiguration.childDecayAt_of_chainAt

end Hilbert16.CleanRoom
