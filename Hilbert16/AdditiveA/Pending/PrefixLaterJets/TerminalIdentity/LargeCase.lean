import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeTerminalLargeCoeff
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeAssembly
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeGenerators
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeKey
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.SeriesCoeff
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The terminal identity for a large inner clock: assembly

For a primary inner clock, the coefficient of the canonical terminal array at an exponent `ν` is the
germ of the prefix value at the last band and label `ν`, read at the real ordinary points with free
coordinates `1`.
Source: `06-additive.tex:1173–1252,1366–1434,1713–1748`; `07-regular.tex:433–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Case

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

theorem largeGerm_eq_zero_of_not_mem (word : List (Fin a)) (sign : Bool) (N : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (κ : Fin 7 → ℕ) (hπ : π ∉ X.prefactors word sign N) :
    X.terminal.largeGerm G word sign (N, π, κ) = 0 := by
  unfold AdditiveATerminalData.largeGerm
  have hz : (fun t : Space n => X.terminal.large word sign N π κ (G.boundedArguments t)) =
      fun _ => 0 := by
    funext t
    simp only [AdditiveChargeData.terminal]
    rw [if_neg fun h' => hπ h'.1]
  rw [hz]
  exact teGerm_zero

/-- The coefficient of a formal monomial of a large inner clock at an exponent. -/
theorem largeMonomial_coeff {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)) (ν : Space m) :
    (X.terminal.largeMonomial G p).coeff (exponentOfCoordinates m ν) =
      ∑ γ : Fin p.2.1.2.2.1 → Option (Fin m), ∑ δ : Fin p.2.1.2.2.2 → Option (Fin m),
        ordinaryGermAt b (fun t => largePrefactorOrd hmodel X G r0 p.1 p.2.1 γ δ (complexify t)) *
          ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
            largePrefactorUnit hmodel X G r0 p.2.1 (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
              ∏ g, additiveLargeGenFun hmodel X G g y ^ p.2.2 g)).coeff
            (exponentOfCoordinates m (ν - largePrefactorShift hmodel X G r0 p.1 p.2.1 γ δ)) := by
  rw [largeMonomial_eq hmodel X G hc p, teCoeff_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [teCoeff_sum]
  exact Finset.sum_congr rfl fun δ _ => teCoeff_const_mono_mul _ _ _ _

/-- The terminal identity for a primary inner clock. -/
theorem additiveTerminal_coeff_primary {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (word : List (Fin a)) (sign : Bool) (ν : Space m) :
    ((additiveATerminalArray X.terminal G word) sign).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => additivePrefixValue hmodel X G word sign m le_rfl ν
        (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) := by
  classical
  rw [additiveChargeTerminal_coeff_large hmodel X G hc word sign,
    additivePrefixValue_last_primary_germ hmodel X G hc word sign ν]
  set n' := additiveCharge hmodel G ν with hn'
  set μ := exponentOfCoordinates m ν with hμ
  -- the coefficient of the flag evaluation of a unit prefactor times a generator monomial
  let C : ∀ (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ), (Fin π.2.2.1 → Option (Fin m)) →
      (Fin π.2.2.2 → Option (Fin m)) → (Fin 7 → ℕ) → ComplexOrdinaryGerm b :=
    fun N π γ δ κ => ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
      largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
        ∏ g, additiveLargeGenFun hmodel X G g y ^ κ g)).coeff
      (exponentOfCoordinates m (ν - largePrefactorShift hmodel X G r0 N π γ δ))
  let O : ∀ (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ), (Fin π.2.2.1 → Option (Fin m)) →
      (Fin π.2.2.2 → Option (Fin m)) → ComplexOrdinaryGerm b :=
    fun N π γ δ => ordinaryGermAt b (fun t => largePrefactorOrd hmodel X G r0 N π γ δ (complexify t))
  let L : ℕ → (ℤ × ℤ × ℕ × ℕ) → (Fin 7 → ℕ) → ComplexOrdinaryGerm b :=
    fun N π κ => X.terminal.largeGerm G word sign (N, π, κ)
  set Fn : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ) → ComplexOrdinaryGerm b :=
    fun p => X.terminal.largeGerm G word sign p * (X.terminal.largeMonomial G p).coeff μ with hFn
  have hF : ∀ N π κ, Fn (N, π, κ) = ∑ γ, ∑ δ, O N π γ δ * (L N π κ * C N π γ δ κ) := by
    intro N π κ
    simp only [hFn]
    rw [hμ, largeMonomial_coeff hmodel X G hc (N, π, κ) ν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  have hCz : ∀ N π γ δ κ, N ≠ n' → C N π γ δ κ = 0 := fun N π γ δ κ hN =>
    flagEvaluation_coeff_eq_zero_of_charge hmodel X G hc π γ δ ν hN _
  have hLz : ∀ N π κ, π ∉ X.prefactors word sign N → L N π κ = 0 := fun N π κ hπ =>
    largeGerm_eq_zero_of_not_mem X G word sign N π κ hπ
  have hkey := fun (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
      (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) =>
    additiveLarge_key hmodel X G hc word sign hπ γ δ (ν - largePrefactorShift hmodel X G r0 n' π γ δ)
  -- the support of the family
  have hsupp : Function.support Fn ⊆ ⋃ π ∈ (X.prefactors word sign n' : Set (ℤ × ℤ × ℕ × ℕ)),
      ⋃ γ : Fin π.2.2.1 → Option (Fin m), ⋃ δ : Fin π.2.2.2 → Option (Fin m),
        (fun κ => (n', π, κ)) '' Function.support (fun κ => L n' π κ * C n' π γ δ κ) := by
    rintro ⟨N, π, κ⟩ hp
    rw [Function.mem_support, hF] at hp
    have hN : N = n' := by
      by_contra hN
      exact hp (Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
        rw [hCz N π γ δ κ hN, mul_zero, mul_zero])
    subst hN
    have hπ : π ∈ X.prefactors word sign n' := by
      by_contra hπ
      exact hp (Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
        rw [hLz n' π κ hπ, zero_mul, mul_zero])
    obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have hne : L n' π κ * C n' π γ δ κ ≠ 0 := fun h => hδ (by rw [h, mul_zero])
    simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support]
    exact ⟨π, hπ, γ, δ, κ, hne, rfl⟩
  have hfin : (Function.support Fn).Finite := by
    refine Set.Finite.subset ?_ hsupp
    refine Set.Finite.biUnion (X.prefactors word sign n').finite_toSet fun π hπ => ?_
    exact Set.finite_iUnion fun γ => Set.finite_iUnion fun δ => ((hkey π hπ γ δ).1).image _
  -- reduce to the charge `n'`
  have h1 : ∑ᶠ p, Fn p = ∑ᶠ q : (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ), Fn (n', q) := by
    rw [finsum_curry Fn hfin]
    refine finsum_eq_single _ n' fun N hN => finsum_eq_zero_of_forall_eq_zero fun q => ?_
    obtain ⟨π, κ⟩ := q
    rw [hF]
    exact Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
      rw [hCz N π γ δ κ hN, mul_zero, mul_zero]
  have hfin' : (Function.support fun q : (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ) => Fn (n', q)).Finite := by
    refine (hfin.image Prod.snd).subset fun q hq => ⟨(n', q), hq, rfl⟩
  have h2 : ∑ᶠ q : (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ), Fn (n', q) =
      ∑ π ∈ X.prefactors word sign n', ∑ᶠ κ, Fn (n', π, κ) := by
    rw [finsum_curry (fun q : (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ) => Fn (n', q)) hfin']
    refine finsum_eq_sum_of_support_subset _ fun π hπ => ?_
    rw [Finset.mem_coe]
    by_contra hπ'
    exact hπ (finsum_eq_zero_of_forall_eq_zero fun κ => by
      rw [hF]
      exact Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
        rw [hLz n' π κ hπ', zero_mul, mul_zero])
  rw [h1, h2]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hfγδ : ∀ γ δ, Function.HasFiniteSupport (fun κ => O n' π γ δ * (L n' π κ * C n' π γ δ κ)) :=
    fun γ δ => ((hkey π hπ γ δ).1).subset fun κ hκ h =>
      hκ (by simp only at h ⊢; rw [h, mul_zero])
  have hfγ : ∀ γ, Function.HasFiniteSupport
      (fun κ => ∑ δ, O n' π γ δ * (L n' π κ * C n' π γ δ κ)) := by
    intro γ
    refine (Set.finite_iUnion fun δ => hfγδ γ δ).subset fun κ hκ => ?_
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hκ
    exact Set.mem_iUnion.mpr ⟨δ, hδ⟩
  rw [finsum_congr fun κ => hF n' π κ, ← sum_finsum_comm _ _ fun γ _ => hfγ γ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← sum_finsum_comm _ _ fun δ _ => hfγδ γ δ]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← mul_finsum' _ _ (hkey π hπ γ δ).1, (hkey π hπ γ δ).2]

end Case

end Hilbert16.AdditiveA
