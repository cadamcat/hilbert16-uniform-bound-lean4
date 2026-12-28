import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailItems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.SymbolBandItems
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # The retained scales and the retained symbol series read only items

A retained scale coefficient is the congruent product of the retained exponential coefficient and the displayed monomial, and
the retained symbol series descends from the retained scales by the series algebra. So their coefficient tails read only the
items of their requests, and only the data before the ceiling, when the later symbols at the slot do.
Source: `04-calculus.tex:141–158,245–313,314–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem tailCore_cast_reads {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} (h : π = π') {T : PacketTailCore C D p π g}
    (hT : T.ReadsItems ∧ T.ReadsBeforeCeiling) :
    (h ▸ T : PacketTailCore C D p π' g).ReadsItems ∧ (h ▸ T : PacketTailCore C D p π' g).ReadsBeforeCeiling := by
  subst h
  exact hT

theorem retainedMonomialCoef_reads (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (γ : Space m) (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    (retainedMonomialCoef C D p hp γ hγ).tail.ReadsItems ∧ (retainedMonomialCoef C D p hp γ hγ).tail.ReadsBeforeCeiling :=
  ⟨displayedMonomialTailCoreOf_readsItems C D p hp γ hγ _ _, displayedMonomialTailCoreOf_readsBeforeCeiling C D p hp γ hγ _ _⟩

theorem retainedScaleMonomial_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    (retainedScaleMonomial C D p l hp hl).tail.ReadsItems ∧ (retainedScaleMonomial C D p l hp hl).tail.ReadsBeforeCeiling :=
  retainedMonomialCoef_reads C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

theorem retainedScaleProduct_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon)
    (hE : Texp.ReadsItems ∧ Texp.ReadsBeforeCeiling) (hM : Tmon.ReadsItems ∧ Tmon.ReadsBeforeCeiling) :
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).ReadsItems ∧
      (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).ReadsBeforeCeiling := by
  have hP := tailCore_cast_reads (add_zero (0 : Space p.val))
    ⟨productTailCoreOf_readsItems (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE.1 hM.1,
      productTailCoreOf_readsBeforeCeiling (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE.2 hM.2⟩
  dsimp only [retainedScaleProduct]
  generalize_proofs
  exact ⟨congrTailCoreOf_readsItems (hp := by assumption) (hg := by assumption) (hind := by assumption)
      (hform := by assumption) hP.1,
    congrTailCoreOf_readsBeforeCeiling (hp := by assumption) (hg := by assumption) (hind := by assumption)
      (hform := by assumption) hP.2⟩

theorem retainedScaleCoef_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleCoef C D p l hp hl hdep).tail.ReadsItems ∧ (retainedScaleCoef C D p l hp hl hdep).tail.ReadsBeforeCeiling := by
  change (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail (retainedScaleMonomial C D p l hp hl).tail
      (retainedScaleControl C D p l hp hl)).ReadsItems ∧
    (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail (retainedScaleMonomial C D p l hp hl).tail
      (retainedScaleControl C D p l hp hl)).ReadsBeforeCeiling
  exact retainedScaleProduct_reads C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_reads C D p hp l) (retainedScaleMonomial_reads C D p l hp hl)

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem retainedScaleSeries_reads (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleSeries C D i hi l hl hdep).ReadsItems ∧ (retainedScaleSeries C D i hi l hl hdep).ReadsBeforeCeiling := by
  have h := retainedScaleCoef_reads C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep
  exact ⟨TailSeries.later_readsItems h.1, TailSeries.later_readsBeforeCeiling h.2⟩

theorem retainedScaleInput_reads (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleInput C D i hi l hl hdep).val.ReadsItems ∧ (retainedScaleInput C D i hi l hl hdep).val.ReadsBeforeCeiling :=
  retainedScaleSeries_reads C D i hi l hl hdep

variable (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

/-- The retained symbol series reads only items, and only the data before the ceiling, when the later symbols at the slot do.
Source: `04-calculus.tex:315–354,356–402`. -/
theorem retainedSymbolSeries_reads
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsItems ∧ (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) :
    (retainedSymbolSeries C D i hi slot σ hsource).ReadsItems ∧
      (retainedSymbolSeries C D i hi slot σ hsource).ReadsBeforeCeiling :=
  ⟨symbolDescent_readsItems C D i hi slot σ hsource _ (fun l hl hdep => (retainedScaleInput_reads C D i hi l hl hdep).1)
      (fun q h => (hσ q h).1),
    symbolDescent_readsBeforeCeiling C D i hi slot σ hsource _
      (fun l hl hdep => (retainedScaleInput_reads C D i hi l hl hdep).2) (fun q h => (hσ q h).2)⟩

end

theorem tailCore_cast_keepsNamed {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} (h : π = π') {T : PacketTailCore C D p π g} (hT : T.KeepsNamed) :
    (h ▸ T : PacketTailCore C D p π' g).KeepsNamed := by
  subst h
  exact hT

theorem retainedMonomialCoef_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (γ : Space m) (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) : (retainedMonomialCoef C D p hp γ hγ).tail.KeepsNamed :=
  displayedMonomialTailCoreOf_keepsNamed C D p hp γ hγ _ _

theorem retainedScaleMonomial_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) : (retainedScaleMonomial C D p l hp hl).tail.KeepsNamed :=
  retainedMonomialCoef_keepsNamed C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

theorem retainedScaleProduct_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon) (hE : Texp.KeepsNamed) (hM : Tmon.KeepsNamed) :
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).KeepsNamed := by
  have hP := tailCore_cast_keepsNamed (add_zero (0 : Space p.val))
    (productTailCoreOf_keepsNamed (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE hM)
  dsimp only [retainedScaleProduct]
  generalize_proofs
  exact congrTailCoreOf_keepsNamed (hp := by assumption) (hg := by assumption) (hind := by assumption)
    (hform := by assumption) hP

theorem retainedScaleCoef_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleCoef C D p l hp hl hdep).tail.KeepsNamed := by
  change (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail (retainedScaleMonomial C D p l hp hl).tail
      (retainedScaleControl C D p l hp hl)).KeepsNamed
  exact retainedScaleProduct_keepsNamed C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_keepsNamed C D p hp l) (retainedScaleMonomial_keepsNamed C D p l hp hl)

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem retainedScaleSeries_keepsNamed (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleSeries C D i hi l hl hdep).KeepsNamed :=
  TailSeries.later_keepsNamed (retainedScaleCoef_keepsNamed C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep)

theorem retainedScaleInput_keepsNamed (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleInput C D i hi l hl hdep).val.KeepsNamed :=
  retainedScaleSeries_keepsNamed C D i hi l hl hdep

variable (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

/-- The retained symbol series names only the domains of its requests when the later symbols at the slot do.
Source: `04-calculus.tex:315–354,356–402`. -/
theorem retainedSymbolSeries_keepsNamed (hσ : ∀ q h, (σ q h slot).toPacketTailCore.KeepsNamed) :
    (retainedSymbolSeries C D i hi slot σ hsource).KeepsNamed :=
  symbolDescent_keepsNamed C D i hi slot σ hsource _ (fun l hl hdep => retainedScaleInput_keepsNamed C D i hi l hl hdep) hσ

end

#print axioms retainedScaleCoef_reads
#print axioms retainedSymbolSeries_reads
#print axioms retainedSymbolSeries_keepsNamed

end Hilbert16.RetestCompatibility.DerivativePassive
