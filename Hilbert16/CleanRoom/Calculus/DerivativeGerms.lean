import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The germs and the marks of the explicit derivative

A constant has a representative at every mark. Sums and products of functions with the same germs at two marks, their
independent jets and the finite raw products of two families have the same germs there. The raw of the explicit derivative
of a member is the slot jet of the raw of the member and, beyond the owning band, the sum of the weighted raw products of the
member with the retained owning symbols; its backgrounds and logarithms are those of the member. So in one band the
derivative has the same germs at two marks wherever the member and the raws of the retained symbols in that band do.
In the same way a function every representative of which has a copy at every mark keeps that property under these
operations, so the terminal raws of the derivative keep the marks when those of the member and of the symbols do.
Source: `04-calculus.tex:90–109,223–241,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Germs

variable {d : ℕ} {t t' : Tag} {y : ComplexSpace d}

/-- The independent jets of two functions with the same germ have the same germ. -/
theorem independentJet_eventuallyEq {f g : ComplexSpace d → ℂ} (h : f =ᶠ[𝓝 y] g)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 y] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with z hz
      simp only [complexIndependentJet, hz]

/-- A constant has the same germ at every two marks. -/
theorem sameGermAt_constant (c : ℂ) (t t' : Tag) (y : ComplexSpace d) : SameGermAt (liftedConstant Tag d c) t t' y :=
  fun _ => ⟨⟨t', Set.mem_univ _, rfl⟩, Filter.EventuallyEq.rfl⟩

theorem sameGermAt_add {f g : LiftedFunction Tag d} (hf : SameGermAt f t t' y) (hg : SameGermAt g t t' y) :
    SameGermAt (liftedAdd f g) t t' y := by
  intro r
  obtain ⟨rF, hF⟩ := hf ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
  obtain ⟨rG, hG⟩ := hg ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
  exact ⟨⟨⟨t', rF.representative, rG.representative, rF.same_lift, rG.same_lift⟩, ⟨rF.contains, rG.contains⟩, rfl⟩,
    hF.add hG⟩

theorem sameGermAt_mul {f g : LiftedFunction Tag d} (hf : SameGermAt f t t' y) (hg : SameGermAt g t t' y) :
    SameGermAt (liftedMul f g) t t' y := by
  intro r
  obtain ⟨rF, hF⟩ := hf ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
  obtain ⟨rG, hG⟩ := hg ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
  exact ⟨⟨⟨t', rF.representative, rG.representative, rF.same_lift, rG.same_lift⟩, ⟨rF.contains, rG.contains⟩, rfl⟩,
    hF.mul hG⟩

theorem sameGermAt_jet {g : LiftedFunction Tag d} (hg : SameGermAt g t t' y) (word : List (ComplexDerivativeSlot d)) :
    SameGermAt (liftedIndependentJet g word) t t' y := by
  intro r
  obtain ⟨r', h⟩ := hg ⟨r.representative, r.contains, r.same_lift⟩
  exact ⟨⟨r'.representative, r'.contains, r'.same_lift⟩, independentJet_eventuallyEq h word⟩

end Germs

theorem sameGermAt_rawProduct {A B : RawCoefficientFamily Tag m n k b} {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    {t t' : Tag} {y : ComplexSpace (n + k)}
    (hA : ∀ p : RawProductIndex A B sign d μ, SameGermAt (A.raw sign ⟨d, p.val.1⟩) t t' y)
    (hB : ∀ p : RawProductIndex A B sign d μ, SameGermAt (B.raw sign ⟨d, p.val.2⟩) t t' y) :
    SameGermAt (liftedRawProduct A B sign d μ) t t' y := by
  intro r
  have cover := (r.representative.mem_domain y).mp r.contains
  choose rA hrA using fun p => hA p ⟨r.representative.left p, (cover p).1, (r.representative.left_lift p).trans r.same_lift⟩
  choose rB hrB using fun p => hB p ⟨r.representative.right p, (cover p).2, (r.representative.right_lift p).trans r.same_lift⟩
  refine ⟨⟨⟨t', fun p => (rA p).representative, fun p => (rB p).representative, fun p => (rA p).same_lift,
    fun p => (rB p).same_lift⟩, (RawProductRepresentative.mem_domain _ y).mpr fun p => ⟨(rA p).contains, (rB p).contains⟩,
    rfl⟩, ?_⟩
  have all : ∀ᶠ x in 𝓝 y, ∀ p : RawProductIndex A B sign d μ,
      (A.raw sign ⟨d, p.val.1⟩).value (r.representative.left p) x = (A.raw sign ⟨d, p.val.1⟩).value (rA p).representative x ∧
        (B.raw sign ⟨d, p.val.2⟩).value (r.representative.right p) x =
          (B.raw sign ⟨d, p.val.2⟩).value (rB p).representative x :=
    Filter.eventually_all.mpr fun p => (hrA p).and (hrB p)
  filter_upwards [all] with x hx
  change ∑ p : RawProductIndex A B sign d μ, _ = ∑ p : RawProductIndex A B sign d μ, _
  exact Finset.sum_congr rfl fun p _ => by rw [(hx p).1, (hx p).2]

/-- The raw of a derivative in one band has the same germs at two marks when the raws of the tail and of the symbols in
that band do. Source: `04-calculus.tex:356–402`. -/
theorem derivRaw_sameGermAt (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}
    (hV : ∀ β : PacketLabel m, β.1.val = j.val → SameGermAt (V.raw sign β) t t' y)
    (hS : ∀ (q : Fin m) (β : PacketLabel m), q.val < j.val → β.1.val = j.val → SameGermAt ((S q).raw sign β) t t' y)
    {α : PacketLabel m} (hα : α.1.val = j.val) : SameGermAt (derivRaw V S p π slot sign α) t t' y := by
  have slotTerm : SameGermAt (derivSlotTerm V slot sign α) t t' y := by
    unfold derivSlotTerm
    split_ifs
    · exact sameGermAt_jet (hV α hα) [slot]
    · exact sameGermAt_constant _ _ _ _
  have mixed : SameGermAt (mixedRaw V S p π sign α) t t' y := by
    unfold mixedRaw
    have below : ∀ q ∈ (bandsFrom p).toList.filter (fun q => q.val < α.1.val), q.val < j.val := by
      intro q hq
      have h := (List.mem_filter.mp hq).2
      simp only [decide_eq_true_eq] at h
      omega
    generalize ((bandsFrom p).toList.filter fun q => q.val < α.1.val) = l at below
    induction l with
    | nil => exact sameGermAt_constant _ _ _ _
    | cons q l ih =>
      refine sameGermAt_add (sameGermAt_rawProduct (fun pr => ?_) (fun pr => ?_))
        (ih fun q' hq' => below q' (List.mem_cons.mpr (Or.inr hq')))
      · dsimp only [weightFamily]
        split_ifs
        · exact sameGermAt_mul (sameGermAt_constant _ _ _ _) (hV _ hα)
        · exact sameGermAt_constant _ _ _ _
      · dsimp only [prefixFamily]
        split_ifs
        · exact hS q _ (below q (List.mem_cons.mpr (Or.inl rfl))) hα
        · exact sameGermAt_constant _ _ _ _
  unfold derivRaw
  split_ifs
  · exact slotTerm
  · exact sameGermAt_add slotTerm mixed

section Marks

/-- Every representative of a function has a copy at every mark, with the same domain and values. -/
def MarksFree {d : ℕ} (g : LiftedFunction Tag d) : Prop :=
  ∀ (r : g.Representative) (t : Tag), ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r

variable {d : ℕ}

theorem marksFree_constant (c : ℂ) : MarksFree (liftedConstant Tag d c) :=
  fun _ t => ⟨t, rfl, rfl, rfl⟩

theorem marksFree_add {f g : LiftedFunction Tag d} (hf : MarksFree f) (hg : MarksFree g) : MarksFree (liftedAdd f g) := by
  intro r t
  obtain ⟨rF, tF, dF, vF⟩ := hf r.repF t
  obtain ⟨rG, tG, dG, vG⟩ := hg r.repG t
  refine ⟨⟨t, rF, rG, tF, tG⟩, rfl, ?_, ?_⟩
  · change f.domain rF ∩ g.domain rG = f.domain r.repF ∩ g.domain r.repG
    rw [dF, dG]
  · change (fun y => f.value rF y + g.value rG y) = fun y => f.value r.repF y + g.value r.repG y
    rw [vF, vG]

theorem marksFree_mul {f g : LiftedFunction Tag d} (hf : MarksFree f) (hg : MarksFree g) : MarksFree (liftedMul f g) := by
  intro r t
  obtain ⟨rF, tF, dF, vF⟩ := hf r.repF t
  obtain ⟨rG, tG, dG, vG⟩ := hg r.repG t
  refine ⟨⟨t, rF, rG, tF, tG⟩, rfl, ?_, ?_⟩
  · change f.domain rF ∩ g.domain rG = f.domain r.repF ∩ g.domain r.repG
    rw [dF, dG]
  · change (fun y => f.value rF y * g.value rG y) = fun y => f.value r.repF y * g.value r.repG y
    rw [vF, vG]

theorem marksFree_jet {g : LiftedFunction Tag d} (hg : MarksFree g) (word : List (ComplexDerivativeSlot d)) :
    MarksFree (liftedIndependentJet g word) := by
  intro r t
  obtain ⟨r', t', d', v'⟩ := hg r t
  refine ⟨r', t', d', ?_⟩
  change complexIndependentJet word (g.value r') = complexIndependentJet word (g.value r)
  rw [v']

end Marks

theorem marksFree_rawProduct {A B : RawCoefficientFamily Tag m n k b} {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hA : ∀ p : RawProductIndex A B sign d μ, MarksFree (A.raw sign ⟨d, p.val.1⟩))
    (hB : ∀ p : RawProductIndex A B sign d μ, MarksFree (B.raw sign ⟨d, p.val.2⟩)) :
    MarksFree (liftedRawProduct A B sign d μ) := by
  intro r t
  choose rA tA dA vA using fun p => hA p (r.left p) t
  choose rB tB dB vB using fun p => hB p (r.right p) t
  refine ⟨⟨t, rA, rB, tA, tB⟩, rfl, ?_, ?_⟩
  · change (⋂ p : RawProductIndex A B sign d μ, (A.raw sign ⟨d, p.val.1⟩).domain (rA p) ∩
        (B.raw sign ⟨d, p.val.2⟩).domain (rB p)) =
      ⋂ p : RawProductIndex A B sign d μ, (A.raw sign ⟨d, p.val.1⟩).domain (r.left p) ∩
        (B.raw sign ⟨d, p.val.2⟩).domain (r.right p)
    simp only [dA, dB]
  · funext x
    change ∑ p : RawProductIndex A B sign d μ, _ = ∑ p : RawProductIndex A B sign d μ, _
    exact Finset.sum_congr rfl fun p _ => by rw [vA p, vB p]

/-- The terminal raw of a derivative keeps the marks when the terminal raws of the tail and of the symbols do.
Source: `04-calculus.tex:90–109,141–158,356–402`. -/
theorem derivRaw_marksFree (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (hV : ∀ μ : Space m, MarksFree (V.raw sign (PacketLabel.leaf m μ)))
    (hS : ∀ (q : Fin m) (μ : Space m), MarksFree ((S q).raw sign (PacketLabel.leaf m μ))) (ν : Space m) :
    MarksFree (derivRaw V S p π slot sign (PacketLabel.leaf m ν)) := by
  have slotTerm : MarksFree (derivSlotTerm V slot sign (PacketLabel.leaf m ν)) := by
    unfold derivSlotTerm
    split_ifs
    · exact marksFree_jet (hV ν) [slot]
    · exact marksFree_constant _
  have mixed : MarksFree (mixedRaw V S p π sign (PacketLabel.leaf m ν)) := by
    unfold mixedRaw
    generalize ((bandsFrom p).toList.filter fun q => q.val < (PacketLabel.leaf m ν).1.val) = l
    induction l with
    | nil => exact marksFree_constant _
    | cons q l ih =>
      refine marksFree_add (marksFree_rawProduct (fun pr => ?_) (fun pr => ?_)) ih
      · dsimp only [weightFamily]
        split_ifs
        · exact marksFree_mul (marksFree_constant _) (hV pr.val.1)
        · exact marksFree_constant _
      · dsimp only [prefixFamily]
        split_ifs
        · exact hS q pr.val.2
        · exact marksFree_constant _
  unfold derivRaw
  split_ifs
  · exact slotTerm
  · exact marksFree_add slotTerm mixed


namespace DerivativeRule

variable {C : PacketCore Tag F n b}

/-- In one band the explicit derivative of a member has the same germs at two marks when the member and the raws in that
band of the retained owning symbols of the nodes before it do: its raws are formed from those, and its backgrounds and
logarithms are those of the member.
Source: `04-calculus.tex:90–109,223–241,356–402`. -/
theorem keptAtom_sameGerms {P : FrameAtom C} {law : Hilbert16.LocalElimination.ComplexDatumLaw P.core}
    {slot : ComplexDerivativeSlot (n + k)} {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}
    (member : SameGerms P.core sign j t t' y)
    (symbols : ∀ (q : Fin m) (β : PacketLabel m), q.val < j.val → β.1.val = j.val →
      SameGermAt ((Calculation.symbols P.core law q slot).atlas.raw sign β) t t' y) :
    SameGerms (keptAtom P law slot).core sign j t t' y where
  raw α hα := by
    change SameGermAt ((retainedKept (bands_positive P) P.core law.choose slot).core.raw sign α) t t' y
    rw [retainedKept_raw (bands_positive P) P.core law.choose slot sign α]
    exact derivRaw_sameGermAt _ _ _ _ slot sign member.raw symbols hα
  backgroundRaw l α hα := by
    rw [show (keptAtom P law slot).core.backgroundAtlas = P.core.backgroundAtlas from
      (keptConstruction P law slot).restriction.backgroundAtlas]
    exact member.backgroundRaw l α hα
  background l := by
    rw [show (keptAtom P law slot).core.background = P.core.background from
      (keptConstruction P law slot).restriction.background]
    exact member.background l
  logarithm l := by
    rw [show (keptAtom P law slot).core.logarithm = P.core.logarithm from
      (keptConstruction P law slot).restriction.logarithm]
    exact member.logarithm l

/-- The terminal raws of the explicit derivative of a member keep the marks when those of the member and of the retained
owning symbols do. Source: `04-calculus.tex:90–109,141–158,356–402`. -/
theorem keptAtom_marksFree {P : FrameAtom C} {law : Hilbert16.LocalElimination.ComplexDatumLaw P.core}
    {slot : ComplexDerivativeSlot (n + k)} (member : TerminalMarksFree P.core.toPacketAtlas)
    (symbols : ∀ q : Fin m, TerminalMarksFree (Calculation.symbols P.core law q slot).atlas) :
    TerminalMarksFree (keptAtom P law slot).core.toPacketAtlas := by
  intro sign ν
  change MarksFree ((retainedKept (bands_positive P) P.core law.choose slot).core.raw sign (PacketLabel.leaf m ν))
  rw [retainedKept_raw (bands_positive P) P.core law.choose slot sign]
  exact derivRaw_marksFree _ _ _ _ slot sign (fun μ => member sign μ) (fun q μ => symbols q sign μ) ν

end DerivativeRule

#print axioms sameGermAt_rawProduct
#print axioms derivRaw_sameGermAt
#print axioms DerivativeRule.keptAtom_sameGerms
#print axioms derivRaw_marksFree
#print axioms DerivativeRule.keptAtom_marksFree

end Hilbert16.CleanRoom.JointGrowth
