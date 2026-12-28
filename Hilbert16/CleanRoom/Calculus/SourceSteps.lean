import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OldTransitions
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The old reads of the sources from those of their packets

In the bands a source is read as its packet, so the raw functions which a packet pays are those of the source. A transition of a
packet pays the transition of its source with the same truncation, when the read terms of the source are the kept terms of the
packet. Below the last band the children are those of the packet. At the last band the children of the source are the ordinary
coefficients of the packet, which are read at every determination over the rooms of the coefficients, with the values of the children
of the packet there.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.Stage
  Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

section Labels

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label at the terminal depth is the leaf of its exponent. -/
theorem label_eq_leaf (α : PacketLabel m) (h : α.1.val = m) : α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

/-- Above the terminal depth a filled atlas has the raw functions of the atlas. -/
theorem filledRaw_short (A : PacketAtlas Tag F n b) (sign : Bool) (α : PacketLabel m) (h : α.1.val ≠ m) :
    filledRaw A sign α = A.raw sign α :=
  dite_eq_right fun h' => h h'.1

/-- Over the room of its coefficient a label at the terminal depth of a filled atlas is read at every determination, with the values
of the atlas near the point. Source: `04-calculus.tex:90–109`. -/
theorem filled_deep_germ (A : PacketAtlas Tag F n b) (positive : 0 < m) (sign : Bool) (α : PacketLabel m) (h : α.1.val = m)
    {t t' : Tag} {x : ComplexSpace (n + k)} (hx : (fun j => x (Fin.castAdd k j)) ∈ coefficientRoom A sign (castLeaf α h))
    (r : RepresentativeAt (A.raw sign α) t x) :
    ∃ r' : RepresentativeAt ((filled A).raw sign α) t' x,
      ((filled A).raw sign α).value r'.representative =ᶠ[𝓝 x] (A.raw sign α).value r.representative := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  exact filled_leaf_germ A positive sign c hx r

end Labels

section Sources

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  {O : PacketRequest m (n + q) k (Fin.append b u)} {ι : Type} {T : ControlledPacketTests F (Fin.append b u) O ι}

include symbols A₀ in
/-- The raw functions which a packet pays in the bands are those of its source. -/
theorem RawsPaid.source {mark : ι → Bool → Fin m → Tag} {s : Source m q} {Y : Finset (Bool × PacketLabel m)} {d : ℕ}
    {H : RateThreshold m} {κ K p : ℝ} (h : RawsPaid T mark (packetAtlas symbols A₀ s) Y d H κ K p) :
    RawsPaid T mark (sourceAtlas symbols A₀ s) Y d H κ K p := fun i sign j α asked z hz clear => by
  have e : (sourceAtlas symbols A₀ s).raw sign ⟨j.castSucc, α⟩ = (packetAtlas symbols A₀ s).raw sign ⟨j.castSucc, α⟩ :=
    sourceAtlas_band symbols A₀ s sign j α
  rw [e]
  exact h i sign j α asked z hz clear

/-- The transitions of the packets pay the transitions of their sources at some labels of one band, when the read terms of the sources
are the kept terms of the truncations. Below the last band the children are read at the next marks of the packets; at the last band
they are read at every mark, over the rooms of the coefficients of the children below the budget.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/
theorem stepsRead_of_paid {mark next : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)}
    {β : ℝ} {d : ℕ} {H : RateThreshold m} {K : ℝ} {Box : Set (ComplexSpace ((n + q) + k))}
    (paid : ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A₀ clean sign x.1 j.val →
      ∃ (trim : Bool) (Zt : List (TransitionRequest m)) (next' : ι → Bool → Fin m → Tag),
        (⟨sign, j, prefixOf j.castSucc x.2, β⟩ : TransitionRequest m) ∈ Zt ∧
        (∀ T' : PrefixTruncation (packetAtlas symbols A₀ x.1).tree sign j (prefixOf j.castSucc x.2) β,
          readTerms clean x.1 (prefixOf j.castSucc x.2) T'.terms = keptTerms trim T'.terms) ∧
        StepsPaid T mark next' (fun sign j => S.context.logarithm sign j j) (packetAtlas symbols A₀ x.1) trim Zt d H K ∧
        (∀ i, j.val + 1 < m → next' i sign j = next i sign j) ∧
        (j.val + 1 = m → ∀ y ∈ Box, ∀ a ∈ (packetAtlas symbols A₀ x.1).tree.children sign j (prefixOf j.castSucc x.2), a < max 0 β + 1 →
          ∀ h : (PacketLabel.child j (prefixOf j.castSucc x.2) a).1.val = m,
            (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas symbols A₀ x.1) sign (castLeaf _ h))) :
    StepsRead symbols A₀ clean T mark next sign j Z β d H K Box := by
  intro i x hx at' hν z clear high target inBox
  obtain ⟨trim, Zt, next', mem, terms, steps, follows, rooms⟩ := paid x hx at' hν
  obtain ⟨T', small, r, s, f, bound⟩ := steps i _ mem z clear high target
  refine ⟨T', small, ?_⟩
  rw [terms T']
  have parent : (sourceAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩ =
      (packetAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩ := sourceAtlas_band symbols A₀ x.1 sign j _
  rw [parent]
  by_cases inner : j.val + 1 < m
  · have children : (fun a => (sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a)) =
        fun a => (packetAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a) :=
      funext fun a => filledRaw_short _ sign _ (by change j.val + 1 ≠ m; omega)
    rw [children, ← follows i inner]
    exact ⟨r, s, f, bound⟩
  · have last : j.val + 1 = m := by omega
    have positive : 0 < m := by omega
    have deep (a : ℝ) : (PacketLabel.child j (prefixOf j.castSucc x.2) a).1.val = m := last
    have inTerms (a : keptTerms trim T'.terms) : a.val ∈ (packetAtlas symbols A₀ x.1).tree.children sign j (prefixOf j.castSucc x.2) := by
      have h := a.property
      unfold keptTerms at h
      split_ifs at h
      · exact ((T'.exact_terms a.val).mp (Finset.mem_filter.mp h).1).1
      · exact ((T'.exact_terms a.val).mp h).1
    have memT (a : keptTerms trim T'.terms) : a.val ∈ T'.terms := by
      have h := a.property
      unfold keptTerms at h
      split_ifs at h
      · exact (Finset.mem_filter.mp h).1
      · exact h
    have each (a : keptTerms trim T'.terms) := filled_deep_germ (packetAtlas symbols A₀ x.1) positive sign _ (deep a.val)
      (t' := next i sign j) (rooms last _ inBox a.val (inTerms a) (small a.val (memT a)) (deep a.val)) (s a)
    let s' (a : keptTerms trim T'.terms) := (each a).choose
    have near : ∀ᶠ y in 𝓝 ((T.test i).input z), ∀ a : keptTerms trim T'.terms,
        ((sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s' a).representative y =
          ((packetAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s a).representative y :=
      eventually_all.mpr fun a => (each a).choose_spec
    refine ⟨r, s', f, fun w hw => ?_⟩
    have same : (fun y => ((packetAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩).value r.representative y -
        ∑ a : keptTerms trim T'.terms, Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value f.representative y)) *
          ((sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s' a).representative y) =ᶠ[𝓝 ((T.test i).input z)]
        fun y => ((packetAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩).value r.representative y -
          ∑ a : keptTerms trim T'.terms, Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value f.representative y)) *
            ((packetAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s a).representative y := by
      filter_upwards [near] with y hy
      simp only [hy]
    rw [(complexIndependentJet_eventuallyEq same w).self_of_nhds]
    exact bound w hw

/-- The read terms of a source at a prefix of one band are trimmed: at the zero prefix of a positive main scalar, of an equation and of
the symbol of the node. Source: `04-calculus.tex:494–537`. -/
def TrimmedAt (cl : Bool) (j : Fin m) (s : Source m q) (α : Space j.castSucc.val) : Prop :=
  α = 0 ∧ ((s = .main ∧ cl = true) ∨ (∃ r, s = .equation r) ∨ ∃ l im, s = .symbol j l im)

open Classical in
/-- The read terms of a source are its kept terms, trimmed exactly where they are trimmed. Source: `04-calculus.tex:494–537`. -/
theorem readTerms_kept {j : Fin m} {s : Source m q} {α : Space j.castSucc.val} (reached : ofPrefix j.castSucc α ∈ sourceLabels clean s)
    (at' : Source.At (j.val + 1) s) (T : Finset ℝ) : readTerms clean s α T = keptTerms (decide (TrimmedAt clean j s α)) T := by
  by_cases hα : α = 0
  · subst hα
    cases s with
    | main =>
      cases clean with
      | false =>
        rw [readTerms_main, decide_eq_false]
        · rfl
        · rintro ⟨-, ⟨-, h⟩ | ⟨r, h⟩ | ⟨l, im, h⟩⟩ <;> cases h
      | true =>
        rw [readTerms_zero _ T (Or.inl ⟨rfl, rfl⟩), decide_eq_true ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩]
        rfl
    | equation r =>
      rw [readTerms_zero _ T (Or.inr (Or.inl ⟨r, rfl⟩)), decide_eq_true ⟨rfl, Or.inr (Or.inl ⟨r, rfl⟩)⟩]
      rfl
    | symbol i l im =>
      by_cases hi : i = j
      · subst hi
        rw [readTerms_zero _ T (Or.inr (Or.inr ⟨l, im, rfl⟩)), decide_eq_true ⟨rfl, Or.inr (Or.inr ⟨l, im, rfl⟩)⟩]
        rfl
      · have lt : i.val < j.val := lt_of_le_of_ne (Nat.lt_succ_iff.mp at') fun e => hi (Fin.ext e)
        rw [decide_eq_false]
        · show T.filter _ = T
          refine Finset.filter_true_of_mem fun a _ => ?_
          rw [ofPrefix_zero, zero_add]
          show cut i.val (unit j a) = 0 ∧ 0 ≤ exponentCoordinates m (unit j a) i
          refine ⟨cut_unit_ge lt.le a, ?_⟩
          rw [unit_coordinates, if_neg hi]
        · rintro ⟨-, ⟨h, -⟩ | ⟨r, h⟩ | ⟨l', im', h⟩⟩
          · cases h
          · cases h
          · injection h with h1
            exact hi h1
  · rw [readTerms_nonzero _ reached hα T, decide_eq_false fun h => hα h.1]
    rfl

open Classical in
/-- The transitions of the sources at some labels of one band from those of their packets, with the terms trimmed exactly where the
read terms are: at the zero prefix of a positive main scalar, of an equation and of the symbol of the node. Below the last band the
children are read at the next marks of the packets; at the last band they are read at every mark, over the rooms of the coefficients.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/
theorem stepsRead_of_steps {mark next : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)}
    {β : ℝ} {d : ℕ} {H : RateThreshold m} {K : ℝ} {Box : Set (ComplexSpace ((n + q) + k))}
    (paid : ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A₀ clean sign x.1 j.val →
      ∃ (Zt : List (TransitionRequest m)) (next' : ι → Bool → Fin m → Tag),
        (⟨sign, j, prefixOf j.castSucc x.2, β⟩ : TransitionRequest m) ∈ Zt ∧
        StepsPaid T mark next' (fun sign j => S.context.logarithm sign j j) (packetAtlas symbols A₀ x.1)
          (decide (TrimmedAt clean j x.1 (prefixOf j.castSucc x.2))) Zt d H K ∧
        (∀ i, j.val + 1 < m → next' i sign j = next i sign j) ∧
        (j.val + 1 = m → ∀ y ∈ Box, ∀ a ∈ (packetAtlas symbols A₀ x.1).tree.children sign j (prefixOf j.castSucc x.2), a < max 0 β + 1 →
          ∀ h : (PacketLabel.child j (prefixOf j.castSucc x.2) a).1.val = m,
            (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas symbols A₀ x.1) sign (castLeaf _ h))) :
    StepsRead symbols A₀ clean T mark next sign j Z β d H K Box := by
  refine stepsRead_of_paid symbols A₀ clean fun x hx at' hν => ?_
  obtain ⟨Zt, next', mem, steps, follows, rooms⟩ := paid x hx at' hν
  have reached : ofPrefix j.castSucc (prefixOf j.castSucc x.2) ∈ sourceLabels clean x.1 := by
    rw [ofPrefix_prefixOf]
    have h : cut j.castSucc.val x.2 = x.2 := hν.1.1
    rw [h]
    exact hν.2
  exact ⟨_, Zt, next', mem, fun T' => readTerms_kept clean reached at' T'.terms, steps, follows, rooms⟩

#print axioms filled_deep_germ
#print axioms readTerms_kept
#print axioms stepsRead_of_steps
#print axioms RawsPaid.source
#print axioms stepsRead_of_paid

end Sources

end Hilbert16.CleanRoom.Series
