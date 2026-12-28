import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestFormalZeroUniqueness
import Hilbert16.CleanRoom.Tools.RetestPrefixDerivativeShift
import Hilbert16.CleanRoom.Tools.RetestSharedRealTargets
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.EliminationCharts.FinitePacketRequestProof
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common leading germ on physically identical real charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Retest Hilbert16.OwningSymbols
open scoped Topology

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketCore Tag' F n b} {R : PacketRequest m n k b}

/-- The ratio of two normalizing monomials at a physical flag target is
exactly the monomial of their exponent difference. -/
theorem PacketTargets.normalizedValue_ratio (T : PacketTargets C R) (ν μ : FlagExponent m) (q : ℕ) :
    T.normalizedValue ν q =
      (Real.exp (-(∑ j, exponentCoordinates m (μ-ν) j * T.flag.scale q j)) : ℂ) * T.normalizedValue μ q := by
  rw [PacketTargets.normalizedValue_real,PacketTargets.normalizedValue_real,Complex.ofReal_exp,← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  have expEq : μ = (μ-ν)+ν := (sub_add_cancel μ ν).symm
  have coords (j : Fin m) : exponentCoordinates m μ j = exponentCoordinates m (μ-ν) j + exponentCoordinates m ν j := by
    have h := congrArg (fun x => exponentCoordinates m x j) expEq
    rw [exponentCoordinates_add_exact,Pi.add_apply] at h
    exact h
  have sumEq : (∑ j, (exponentCoordinates m μ j : ℂ) * (T.flag.scale q j : ℂ)) =
      (∑ j, (exponentCoordinates m (μ-ν) j : ℂ) * (T.flag.scale q j : ℂ)) +
        ∑ j, (exponentCoordinates m ν j : ℂ) * (T.flag.scale q j : ℂ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [coords j,Complex.ofReal_add,add_mul]
  rw [sumEq]
  ring

/-- For a fixed ordinary probe, the actual leading estimate is a
convergent normalized physical value. -/
theorem PacketTargets.normalizedValue_limit_constant (T : PacketTargets C R) (ν : FlagExponent m)
    (t : Space n) (ordinary : ∀ q j, T.point q (Fin.castAdd k j) = t j)
    (limit : Tendsto (fun q => T.normalizedValue ν q - T.coefficientValue ν q) atTop (𝓝 0)) :
    Tendsto (T.normalizedValue ν) atTop
      (𝓝 ((C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ)))) := by
  let c := (C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ))
  have coefficient (q : ℕ) : T.coefficientValue ν q = c := by
    unfold PacketTargets.coefficientValue c
    congr 1
    funext j
    rw [ordinary q j]
  have eq : (fun q => T.normalizedValue ν q - T.coefficientValue ν q) =
      fun q => T.normalizedValue ν q - c := funext fun q => by rw [coefficient]
  rw [eq] at limit
  have h := limit.add (tendsto_const_nhds (x := c))
  simpa only [zero_add,sub_add_cancel] using h

/-- If two genuinely nonzero packets have identical real values,
physical scales and backgrounds on a common real room, their first
nonzero signed germ is the same. Their local complex frames and
selected representatives need not coincide. -/
theorem PacketData.sharedReal_leading (D : PacketData C) (D' : PacketData Q)
    (room : C.realDomain ⊆ Q.realDomain)
    (scale : ∀ x ∈ C.realDomain, Q.realScaleFunction x = C.realScaleFunction x)
    (background : ∀ x ∈ C.realDomain, Q.realBackgroundFunction x = C.realBackgroundFunction x)
    (same : ∀ x ∈ C.realDomain, Q.realFunction x = C.realFunction x)
    (nonzero : ¬ C.tree.array.IsZero) (nonzero' : ¬ Q.tree.array.IsZero) :
    ∃ ν : FlagExponent m, (C.tree.array true).coeff ν ≠ 0 ∧ (Q.tree.array true).coeff ν ≠ 0 ∧
      (∀ sign μ, μ < ν → (C.tree.array sign).coeff μ = 0 ∧ (Q.tree.array sign).coeff μ = 0) ∧
      ∀ sign, (C.tree.array sign).coeff ν = (Q.tree.array sign).coeff ν := by
  obtain ⟨ν,hν,before,matched,limits⟩ := realLeadingSeparation D nonzero
  obtain ⟨μ,hμ,before',matched',limits'⟩ := realLeadingSeparation D' nonzero'
  have cnonzero : (C.tree.array true).coeff ν ≠ 0 := by
    obtain ⟨sign,h⟩ := hν
    cases sign
    · rw [matched]
      exact h
    · exact h
  have qnonzero : (Q.tree.array true).coeff μ ≠ 0 := by
    obtain ⟨sign,h⟩ := hμ
    cases sign
    · rw [matched']
      exact h
    · exact h
  obtain ⟨R⟩ := Hilbert16.EliminationCharts.packet_request_nonempty_proof m n k b
  obtain ⟨R₁,refines₁,_,limit₁⟩ := limits R
  obtain ⟨R₂,refines₂,_,limit₂⟩ := limits' R₁
  obtain ⟨U,opened,base,targets⟩ := PacketData.constantOrdinaryTargets D R₂
  let c (t : Space n) := (C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ))
  let d (t : Space n) := (Q.coefficient true (exponentCoordinates m μ)).value (fun j => (t j : ℂ))
  have reads (t : Space n) (ht : t ∈ U) : ∃ T : PacketTargets C R₂,
      Tendsto (T.normalizedValue ν) atTop (𝓝 (c t)) ∧ Tendsto (T.normalizedValue μ) atTop (𝓝 (d t)) := by
    obtain ⟨T,ordinary⟩ := targets t ht
    have hr := fun q => room (T.point_admissible q)
    have hs := fun q => scale _ (T.point_admissible q)
    have hb := fun q => background _ (T.point_admissible q)
    have hv := fun q => same _ (T.point_admissible q)
    let T' := T.transferReal hr hs hb
    have hc := PacketTargets.normalizedValue_limit_constant (T.weaken refines₂) ν t ordinary (limit₁ (T.weaken refines₂))
    have hd := PacketTargets.normalizedValue_limit_constant T' μ t ordinary (limit₂ T')
    refine ⟨T,hc,hd.congr ?_⟩
    intro q
    exact T.transferReal_normalizedValue hr hs hb hv μ q
  have zeroC (h : ∀ t ∈ U, c t = 0) : (C.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    rw [← exponentOfCoordinates_coordinates m ν,← (C.coefficient true (exponentCoordinates m ν)).coefficient_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [opened.mem_nhds base] with t ht
    exact h t ht
  have zeroQ (h : ∀ t ∈ U, d t = 0) : (Q.tree.array true).coeff μ = 0 := by
    apply Subtype.ext
    rw [← exponentOfCoordinates_coordinates m μ,← (Q.coefficient true (exponentCoordinates m μ)).coefficient_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [opened.mem_nhds base] with t ht
    exact h t ht
  have decay (T : PacketTargets C R₂) (ν μ : FlagExponent m) {a b : ℂ} (lt : ν < μ)
      (hc : Tendsto (T.normalizedValue ν) atTop (𝓝 a)) (hd : Tendsto (T.normalizedValue μ) atTop (𝓝 b)) : a = 0 := by
    have hdecay := Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero T.flag (μ-ν) (sub_pos.mpr lt)
    have cast : Tendsto (fun q => (Real.exp (-(∑ j, exponentCoordinates m (μ-ν) j * T.flag.scale q j)) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hdecay
    have negligible := (cast.mul hd).congr (fun q => (PacketTargets.normalizedValue_ratio T ν μ q).symm)
    exact tendsto_nhds_unique hc (by simpa only [zero_mul] using negligible)
  have eq : ν = μ := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with lt | lt
    · apply cnonzero
      apply zeroC
      intro t ht
      obtain ⟨T,hc,hd⟩ := reads t ht
      exact decay T ν μ lt hc hd
    · apply qnonzero
      apply zeroQ
      intro t ht
      obtain ⟨T,hc,hd⟩ := reads t ht
      exact decay T μ ν lt hd hc
  have germ : (C.tree.array true).coeff ν = (Q.tree.array true).coeff μ := by
    apply Subtype.ext
    rw [← exponentOfCoordinates_coordinates m ν,← exponentOfCoordinates_coordinates m μ,
      ← (C.coefficient true (exponentCoordinates m ν)).coefficient_germ,
      ← (Q.coefficient true (exponentCoordinates m μ)).coefficient_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [opened.mem_nhds base] with t ht
    obtain ⟨T,hc,hd⟩ := reads t ht
    rw [eq] at hc
    exact tendsto_nhds_unique hc hd
  subst μ
  refine ⟨ν,cnonzero,qnonzero,fun sign w h => ⟨before sign w h,before' sign w h⟩,?_⟩
  intro sign
  cases sign
  · exact matched.symm.trans (germ.trans matched')
  · exact germ

#print axioms PacketTargets.normalizedValue_ratio
#print axioms PacketData.sharedReal_leading

end Hilbert16.CleanRoom
