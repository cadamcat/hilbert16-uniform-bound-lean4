import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Pending.RetestExtractionIdentity
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Ordinary germs of a passive refinement

An ordinary identity on the refined product domain remains an identity
of germs after forgetting the added ordinary slots.
Source: `04-calculus.tex:1091–1117,1121–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PrimitiveProjection

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- An inhabited product room extends the given ordinary identity to a
neighborhood of the new ordinary limit by fixing one free input. -/
theorem passive_ordinary_germ {T : Type} {M n N k r : ℕ} {F' : FlagSignature M r}
    {b : Space n} {b' : Space N} (Z : PacketCore T F' N b')
    (ord : Fin n ↪ Fin N) (π : Space (N + r) → Space (n + k))
    (inhabited : Z.realDomain.Nonempty)
    (fixed : ∀ x ∈ Z.realDomain, ∀ j, π x (Fin.castAdd k j) = x (Fin.castAdd r (ord j)))
    (base : (fun t : Space N => t ∘ ord) b' = b)
    (g : Space n → ℂ) (g' : Space N → ℂ)
    (hg : AnalyticAt ℝ g b) (hg' : AnalyticAt ℝ g' b')
    (agrees : ∀ x ∈ Z.realDomain, g (fun j => π x (Fin.castAdd k j)) =
      g' (fun j => x (Fin.castAdd r j))) :
    ∀ hπ : AnalyticAt ℝ (fun t : Space N => t ∘ ord) b',
      ComplexOrdinaryGerm.pullback (fun t : Space N => t ∘ ord) hπ base
        (ComplexOrdinaryGerm.ofFun g hg) = ComplexOrdinaryGerm.ofFun g' hg' := by
  intro hπ
  rw [ComplexOrdinaryGerm.pullback_ofFun]
  apply (ComplexOrdinaryGerm.ofFun_eq_iff _ _).mpr
  obtain ⟨x,hx⟩ := inhabited
  let v : Space r := packetFreeInput x
  have hv : v ∈ Z.freeDomain := ((Z.real_domain_product x).mp hx).2
  filter_upwards [Z.ordinaryDomain_open.eventually_mem Z.ordinary_contains] with t ht
  have mem : Fin.append t v ∈ Z.realDomain := by
    apply (Z.real_domain_product _).mpr
    simpa only [Fin.append_left,Fin.append_right] using And.intro ht hv
  have old : (fun j => π (Fin.append t v) (Fin.castAdd k j)) = t ∘ ord := by
    funext j
    rw [fixed _ mem j, Fin.append_left]
    rfl
  simpa only [Function.comp_apply,old,Fin.append_left] using agrees _ mem

/-- With zero ordinary increments the finite coefficient fiber has only
its empty word, so the inserted coefficient is pulled back directly. -/
theorem zero_increment_coefficient {X : Type}
    {c d : Retest.OrdinaryChart X} {m M : ℕ} {source : PairedChartArray m d}
    (T : TaylorRetest (c := c) (m' := M) source) (sign : Bool)
    (zero : ∀ j ν, (T.increment sign j).coeff ν = 0) (ν : Retest.FlagExponent M) :
    T.apply sign ν = ComplexChartMap.pullback T.ordinary
      ((T.insertion.seriesRingHom (source sign).toHahnSeries).coeff ν) := by
  classical
  let a := (T.insertion.seriesRingHom (source sign).toHahnSeries).coeff
  change Retest.extractTaylorCoefficient (T.raw_left_finite sign)
    (T.increment_left_finite sign) (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2 (a p.1)) ν = _
  have empty (μ) : μ ∉ T.incrementSupport sign := by
    intro present
    obtain ⟨j, hj⟩ := (T.exact_increment_support sign μ).mp present
    exact hj (zero j μ)
  unfold Retest.extractTaylorCoefficient
  calc
    _ = coordinateTaylorJet T.ordinary (T.increment sign) [] (a ν) := by
      apply Finset.sum_eq_single (ν, [])
      · intro p hp ne
        have fiber : p ∈ Retest.taylorCoefficientFiber
            (T.rawSupport sign) (T.incrementSupport sign) ν := by simpa using hp
        rcases p with ⟨μ, word⟩
        cases word with
        | nil =>
          have hμ : μ = ν := by simpa using fiber.2.2
          exact (ne (by subst μ; rfl)).elim
        | cons first tail =>
          exact (empty first (fiber.2.1 first (by simp))).elim
      · intro absent
        have hzero : a ν = 0 := by
          by_contra nonzero
          apply absent
          have hν := T.retained_support sign nonzero
          have fiber : (ν, []) ∈ Retest.taylorCoefficientFiber
              (T.rawSupport sign) (T.incrementSupport sign) ν :=
            ⟨hν,by simp,by simp⟩
          simpa using fiber
        simp only [hzero,map_zero]
    _ = _ := by
      have one : chartConstant c 1 = 1 := ComplexChartGerm.ext rfl
      simp [coordinateTaylorJet,one,ComplexChartMap.weightedJet,ComplexChartGerm.iteratedJet,a]

/-- The passive chart's zero increments extract exactly the ordinary pullback
of a constant-exponent germ, at every refined exponent. -/
theorem passive_germ_invariance {T : Type} {m M n N k r : ℕ} {F' : FlagSignature M r}
    {b : Space n} {b' : Space N} (Z : PacketCore T F' N b')
    (ord : Fin n ↪ Fin N) (π : Space (N + r) → Space (n + k))
    (inhabited : Z.realDomain.Nonempty)
    (fixed : ∀ x ∈ Z.realDomain, ∀ j, π x (Fin.castAdd k j) = x (Fin.castAdd r (ord j)))
    (hπ : AnalyticAt ℝ (fun t : Space N => t ∘ ord) b')
    (base : (fun t : Space N => t ∘ ord) b' = b)
    (insertion : Retest.FlagInsertion m M) (increment : Fin n → PairedArray M N b')
    (zero : ∀ j, (increment j).IsZero)
    (sign : Bool) (g : Space n → ℂ) (g' : Space N → ℂ)
    (hg : AnalyticAt ℝ g b) (hg' : AnalyticAt ℝ g' b')
    (agrees : ∀ x ∈ Z.realDomain, g (fun j => π x (Fin.castAdd k j)) =
      g' (fun j => x (Fin.castAdd r j))) (ν : Retest.FlagExponent M) :
    ((retestExtraction insertion (fun t => t ∘ ord) hπ base increment
      (fun j s γ _ => zero j s γ)
      (fun _ => Retest.CoefficientArray.constantHom m _ (ComplexOrdinaryGerm.ofFun g hg))).apply
        sign ν).germ =
      (Retest.CoefficientArray.constantHom M _ (ComplexOrdinaryGerm.ofFun g' hg')).coeff ν := by
  classical
  let source : PairedArray m n b :=
    fun _ => Retest.CoefficientArray.constantHom m _ (ComplexOrdinaryGerm.ofFun g hg)
  let T := retestExtraction insertion (fun t => t ∘ ord) hπ base increment
    (fun j s γ _ => zero j s γ) source
  have inc (j : Fin n) (μ : Retest.FlagExponent M) : (T.increment sign j).coeff μ = 0 :=
    ComplexChartGerm.ext (zero j sign μ)
  change (T.apply sign ν).germ = _
  rw [zero_increment_coefficient T sign inc, Retest.FlagInsertion.coeff_seriesRingHom,
    Retest.CoefficientArray.coeff_constantHom]
  let a := fun μ => (pairedArrayInChart () source sign).coeff μ
  have atZero : (insertion.map (0 : Retest.FlagExponent m)) = 0 :=
    map_zero insertion.addMonoidHom
  have retained (μ : Retest.FlagExponent m) :
      (insertion.extendCoefficients a (insertion.map μ)) = a μ :=
    insertion.orderEmbedding.injective.extend_apply a 0 μ
  by_cases image : ∃ μ, insertion.map μ = ν
  · obtain ⟨μ,rfl⟩ := image
    change (ComplexChartMap.pullback T.ordinary
      (insertion.extendCoefficients a (insertion.map μ))).germ = _
    rw [retained]
    have mapped_zero : insertion.map μ = 0 ↔ μ = 0 :=
      ⟨fun h => insertion.orderEmbedding.injective (h.trans atZero.symm), fun h => h ▸ atZero⟩
    by_cases hz : μ = 0
    · have hmap := mapped_zero.mpr hz
      have ga : (a μ).germ = ComplexOrdinaryGerm.ofFun g hg := by
        change (source sign).coeff μ = _
        simp [source,hz]
      rw [ite_eq_left hmap]
      change ComplexOrdinaryGerm.pullback (fun t : Space N => t ∘ ord) hπ base (a μ).germ = _
      rw [ga]
      exact passive_ordinary_germ Z ord π inhabited fixed base g g' hg hg' agrees hπ
    · have ga : a μ = 0 := by
        apply ComplexChartGerm.ext
        change (source sign).coeff μ = _
        simp [source,hz]
        exact (map_zero (ComplexChartGerm.ringEquiv
          ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))).symm
      rw [ga,map_zero,ite_eq_right (mt mapped_zero.mp hz)]
      exact map_zero (ComplexChartGerm.ringEquiv _)
  · have off : insertion.extendCoefficients a ν = 0 :=
      Function.extend_apply' _ _ _ image
    have nonzero : ν ≠ 0 := fun h => image ⟨0,atZero.trans h.symm⟩
    change (ComplexChartMap.pullback T.ordinary (insertion.extendCoefficients a ν)).germ = _
    rw [off,map_zero,ite_eq_right nonzero]
    exact map_zero (ComplexChartGerm.ringEquiv _)

#print axioms passive_ordinary_germ
#print axioms zero_increment_coefficient
#print axioms passive_germ_invariance

end Hilbert16.CleanRoom.PrimitiveProjection
