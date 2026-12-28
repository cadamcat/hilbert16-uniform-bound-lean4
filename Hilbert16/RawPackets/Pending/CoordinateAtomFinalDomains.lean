import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.PolynomialScaleLossTransport
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.MonomialFieldDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.OrdinaryFieldDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialFieldDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialRoom
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Coordinate atoms retaining every chosen leaf preparation domain

Source: 11-counting.tex:838–871; 02-flags.tex:109–118,159–188;
03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

open Hilbert16.PacketCalculus in
/-- The elementary coordinate polynomial retains its actual final evaluation map,
its preparation domain certificate and its canonical polynomial data and paths.
The complete ordinary and monomial source witnesses belong to the same
chosen leaf fields and maps.
Source: 11-counting.tex:838–871; 02-flags.tex:109–188;
03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652. -/
theorem coordinateAtom_map_with_domainPullbacks
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (j : Fin ((a + n + extra) + T.added)) :
    ∃ Y : AtomicMapAtom X (.coordinate j),
      ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
        (p : RealPacketPolynomial s),
      ∃ M : PreparedPacketEvaluationMap X.field.core Y.field.core,
        M = Y.map.val ∧ PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
        let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket (literalPacketTuple leaf)
          (fun i => (leaf i).evalMap.toLoose) p.complex X.field.data
          (fun i R => (leaf i).evalMap.controlsSame R)
          (fun i => (leaf i).evalMap.growthControlInvariant)
        Y.field.core.realDomain = X.field.core.realDomain ∧
        (∀ x ∈ Y.field.core.realDomain,
          Y.field.value x = p.eval (fun i => (leaf i).field.value x)) ∧
        Y.field.core = poly.core ∧ HEq Y.field.data poly.data ∧
        HEq Y.field.path_supply poly.path_supply ∧ HEq M poly.evaluationMap ∧
        M.prepare = poly.evaluationMap.prepare ∧
        Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe X.field
          (fun i => (leaf i).field) p.complex Y.field) ∧
        ∀ i : Fin s,
          (PreparedScaleLossTransport (leaf i).evalMap ∧
          Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf i).evalMap.prepare ∧
          ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
            ∀ c r s, ((leaf i).field.core.cutoff c).value r = ((leaf i).field.core.cutoff c).value s) ∧
          ∃ (f : Space H.ordinaryCount → ℝ)
            (U : Set (ComplexSpace H.ordinaryCount))
            (V : ComplexSpace H.ordinaryCount → ℂ),
            AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain ∧ IsOpen U ∧
            (∀ t ∈ Metric.closedBall H.point X.extension.radius,
              (fun j => (t j : ℂ)) ∈ U) ∧
            AnalyticOnNhd ℂ V U ∧
            (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
              t ∈ H.coordinates.ordinaryDomain ∧ V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
            (∀ x ∈ X.field.core.realDomain,
              (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
            ∃ hf₀ : AnalyticAt ℝ f H.point,
              OrdinaryFunctionSourceConstruction X.field U V f hf₀ (leaf i).field) ∨
          ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
            (C : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
            N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
            C.field = (leaf i).field ∧
            PreparedScaleLossTransport (leaf i).evalMap ∧
            Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf i).evalMap.prepare ∧
            ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
              ∀ c r s, ((leaf i).field.core.cutoff c).value r = ((leaf i).field.core.cutoff c).value s) ∧
            HEq (leaf i).evalMap N.evaluationMap ∧
            ∃ (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
              (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
              N.core = Hilbert16.ExponentialMonomial.displayedCore H.signature X.field.core γ coeff rep ∧
              HEq N.evaluationMap
                (Hilbert16.ExponentialMonomial.displayedPreparedEvaluationMap H.signature X.field.core γ coeff rep) ∧
              (leaf i).evalMap.prepare = Hilbert16.ExponentialMonomial.displayedSourceRequest H.signature X.field.core γ coeff rep := by
  classical
  obtain ⟨c, ν, r, g, hsupport, hr, hg, hform⟩ := H.elementary j
  let Good := fun Q : LiteralPacketOn H.coordinates X.field =>
    Q.field.core.realDomain = X.field.core.realDomain ∧ PreparedScaleLossTransport Q.evalMap
  let Source := fun Q : LiteralPacketOn H.coordinates X.field =>
    (PreparedScaleLossTransport Q.evalMap ∧
    Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core Q.evalMap.prepare ∧
    ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
      ∀ c r s, (Q.field.core.cutoff c).value r = (Q.field.core.cutoff c).value s) ∧
    ∃ (f : Space H.ordinaryCount → ℝ)
            (U : Set (ComplexSpace H.ordinaryCount))
            (V : ComplexSpace H.ordinaryCount → ℂ),
            AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain ∧ IsOpen U ∧
            (∀ t ∈ Metric.closedBall H.point X.extension.radius,
              (fun j => (t j : ℂ)) ∈ U) ∧
            AnalyticOnNhd ℂ V U ∧
            (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
              t ∈ H.coordinates.ordinaryDomain ∧ V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
            (∀ x ∈ X.field.core.realDomain,
              (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
            ∃ hf₀ : AnalyticAt ℝ f H.point,
              OrdinaryFunctionSourceConstruction X.field U V f hf₀ Q.field) ∨
          ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
            (C : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
            N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
            C.field = Q.field ∧
            PreparedScaleLossTransport Q.evalMap ∧
            Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core Q.evalMap.prepare ∧
            ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
              ∀ c r s, (Q.field.core.cutoff c).value r = (Q.field.core.cutoff c).value s) ∧
            HEq Q.evalMap N.evaluationMap ∧
            ∃ (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
              (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
              N.core = Hilbert16.ExponentialMonomial.displayedCore H.signature X.field.core γ coeff rep ∧
              HEq N.evaluationMap
                (Hilbert16.ExponentialMonomial.displayedPreparedEvaluationMap H.signature X.field.core γ coeff rep) ∧
              Q.evalMap.prepare = Hilbert16.ExponentialMonomial.displayedSourceRequest H.signature X.field.core γ coeff rep
  have ordinary (f : Space H.ordinaryCount → ℝ)
      (hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain) :
      ∃ Q : LiteralPacketOn H.coordinates X.field, Good Q ∧
        (∀ x ∈ X.field.core.realDomain,
          Q.field.value x = f (fun l => x (Fin.castAdd H.freeCount l))) ∧ Source Q := by
    obtain ⟨Q, hQ, ha, hb, hl, hLift, hFree, hDom, hv, M, hM, hMdomains, hcutoff,
        U, V, hU, hKU, hV, hVreal, hroom, hf₀, hsource⟩ :=
      coordinateOrdinaryField_map_with_domainPullbacks H X f hf
    exact ⟨⟨Q, hQ, M, ha, hb, hl, hLift, hFree⟩, ⟨hDom, hM⟩,
      (fun x hx => hv x (by rwa [hDom])),
      Or.inl ⟨hM, hMdomains, hcutoff, f, U, V, hf, hU, hKU, hV, hVreal, hroom, hf₀, hsource⟩⟩
  have monomial (γ : Space H.scaleCount) :
      ∃ Q : LiteralPacketOn H.coordinates X.field, Good Q ∧
        (∀ x ∈ X.field.core.realDomain,
          Q.field.value x = Real.exp (-(∑ l, γ l * H.coordinates.scale x l))) ∧ Source Q := by
    obtain ⟨Q, hQ, ha, hb, hl, hLift, hFree, hDom, hv, M, hM, hMdomains, hcutoff,
        N, C, hTaylor, hC, hmap, coeff, rep, hcore, hdisplayed, hprepare⟩ :=
      coordinateMonomialField_map_with_domainPullbacks H X γ
    exact ⟨⟨Q, hQ, M, ha, hb, hl, hLift, hFree⟩, ⟨hDom, hM⟩,
      (fun x hx => hv x (by rwa [hDom])), Or.inr ⟨γ, N, C, hTaylor, hC, hM, hMdomains, hcutoff,
        hmap, coeff, rep, hcore, hdisplayed, hprepare⟩⟩
  let I := (Fin H.scaleCount × Bool) ⊕ Fin 3
  let values : I → Space (H.ordinaryCount + H.freeCount) → ℝ
    | .inl (l, false), x =>
        Real.exp (-(∑ q, -H.signature.coefficient l q * H.coordinates.scale x q))
    | .inl (l, true), x =>
        Real.exp (H.coordinates.background (fun q => x (Fin.castAdd H.freeCount q)) l)
    | .inr i, x => if i = 0 then r (fun q => x (Fin.castAdd H.freeCount q)) else
        if i = 1 then g (fun q => x (Fin.castAdd H.freeCount q)) else
          Real.exp (-(∑ l, ν l * H.coordinates.scale x l))
  have hex : ∀ i : I, ∃ Q : LiteralPacketOn H.coordinates X.field, Good Q ∧
      (∀ x ∈ X.field.core.realDomain, Q.field.value x = values i x) ∧ Source Q := by
    rintro (⟨l, sign⟩ | i)
    · cases sign with
      | false => exact monomial (fun q => -H.signature.coefficient l q)
      | true =>
        exact ordinary (fun t => Real.exp (H.coordinates.background t l))
          (fun t ht => analyticAt_rexp.comp
            (analyticAt_pi_iff.mp (H.coordinates.background_analytic t ht) l))
    · fin_cases i
      · simpa [values] using ordinary r hr
      · simpa [values] using ordinary g hg
      · simpa [values] using monomial ν
  choose leaf hgood hvalue hsource using hex
  let e := Fintype.equivFin I
  let leaf' : Fin (Fintype.card I) → LiteralPacketOn H.coordinates X.field :=
    fun i => leaf (e.symm i)
  let term : Fin H.scaleCount → RealPacketPolynomial (Fintype.card I) := fun l =>
    .mul (.constant (c l))
      (.mul (.input (e (.inl (l, true)))) (.input (e (.inl (l, false)))))
  let lin : RealPacketPolynomial (Fintype.card I) :=
    (List.ofFn term).foldr RealPacketPolynomial.add (.constant 0)
  let p : RealPacketPolynomial (Fintype.card I) :=
    .add lin (.add (.input (e (.inr 0)))
      (.mul (.input (e (.inr 1))) (.input (e (.inr 2)))))
  have hlin (u : Space (Fintype.card I)) :
      lin.eval u = ∑ l, c l * (u (e (.inl (l, true))) * u (e (.inl (l, false)))) := by
    have hfold (ps : List (RealPacketPolynomial (Fintype.card I))) :
        (ps.foldr RealPacketPolynomial.add (.constant 0)).eval u =
          (ps.map (fun q => q.eval u)).sum := by
      induction ps with
      | nil => rfl
      | cons q qs ih => simp only [List.foldr_cons, RealPacketPolynomial.eval,
          List.map_cons, List.sum_cons, ih]
    rw [hfold]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, term,
      RealPacketPolynomial.eval]
  let tuple := literalPacketTuple leaf'
  let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket tuple
    (fun i => (leaf' i).evalMap.toLoose) p.complex X.field.data
    (fun i R => (leaf' i).evalMap.controlsSame R)
    (fun i => (leaf' i).evalMap.growthControlInvariant)
  have hdomains : ∀ i, Hilbert16.FramePolynomial.PreparationDomainPullbacks
      X.field.core (leaf' i).evalMap.prepare := by
    intro i
    rcases hsource (e.symm i) with ho | hm
    · exact ho.2.1
    · obtain ⟨γ, N, C, hTaylor, hC, hscale, hdom, hrest⟩ := hm
      exact hdom
  obtain ⟨Q, hQroom, hQscale, hQval, hQcore, hQrecipe,
      hQdata, hQpath, hQmap, hQprepare, hQdomains, hQcutoff⟩ :=
    polynomialFullRoomField_with_domainPullbacks H.coordinates X.field X.flag leaf' p
      (fun i => (hgood (e.symm i)).1) (fun i => (hgood (e.symm i)).2) hdomains
  refine ⟨{ field := Q.field
            flag := Q.flag
            cutoff_values := hQcutoff
            backgroundAtlas := Q.backgroundAtlas
            background := Q.background
            logarithm := Q.logarithm
            lift := Q.lift
            free_domain := Q.free_domain
            input_room := fun x hx => by rwa [hQroom]
            value := ?_
            map := ⟨Q.evalMap, hQscale⟩ }, Fintype.card I, leaf', p, Q.evalMap, rfl, hQscale, hQdomains,
      hQroom, hQval, hQcore, hQdata, hQpath, hQmap, hQprepare, hQrecipe,
      fun i => hsource (e.symm i)⟩
  intro x hx _
  rw [hQval x (by rwa [hQroom])]
  change p.eval (fun i => (leaf' i).field.value x) = H.map x j
  have hv : ∀ i : I, (leaf' (e i)).field.value x = values i x := by
    intro i
    simpa only [leaf', Equiv.symm_apply_apply] using hvalue i x hx
  change lin.eval _ + ((leaf' (e (.inr 0))).field.value x +
    (leaf' (e (.inr 1))).field.value x * (leaf' (e (.inr 2))).field.value x) = _
  rw [hlin]
  simp_rw [hv]
  have hxd := X.flag.domain hx
  have happ : Fin.append (fun l => x (Fin.castAdd H.freeCount l))
      (fun l => x (Fin.natAdd H.ordinaryCount l)) = x := by
    funext i
    exact Fin.addCases (fun l => by simp) (fun l => by simp) i
  have hterms : ∀ l, c l * (Real.exp
      (H.coordinates.background (fun q => x (Fin.castAdd H.freeCount q)) l) *
      Real.exp (-(∑ q, -H.signature.coefficient l q * H.coordinates.scale x q))) =
        c l * H.coordinates.scale x l := by
    intro l
    by_cases hcl : c l = 0
    · simp only [hcl, zero_mul]
    have hdep := H.coordinates.dependency _ hxd.1 _ hxd.2 l (hsupport l hcl)
    have hpos := H.coordinates.positive _ hxd.1 _ hxd.2 l
    rw [happ] at hdep hpos
    rw [show -(∑ q, -H.signature.coefficient l q * H.coordinates.scale x q) =
        ∑ q, H.signature.coefficient l q * H.coordinates.scale x q by
          simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]]
    rw [← Real.exp_add, add_comm, ← hdep, Real.exp_log hpos]
  simp only [values, if_pos rfl, show (1 : Fin 3) ≠ 0 by decide, if_false,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  simp_rw [hterms]
  exact (add_assoc _ _ _).symm.trans (hform x hxd).symm


end Hilbert16.RawPackets
