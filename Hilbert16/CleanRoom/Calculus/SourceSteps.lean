import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.FringeReads
/-! # The old reads of the sources from those of their packets

In the bands a source is read as its packet, so the raw functions which a packet pays are those of the source. A transition of a
packet pays the transition of its source with the same truncation, when the read terms of the source are the kept terms of the
packet. Below the last band the children are those of the packet. At the last band the children of the source are the ordinary
coefficients of the packet, which are read at every determination over the rooms of the coefficients, with the values of the children
of the packet there.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.Stage
  Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

section Labels

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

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

end Sources

end Hilbert16.CleanRoom.Series
