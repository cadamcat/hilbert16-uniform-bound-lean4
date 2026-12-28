import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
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
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.ScaledOrdinaryFunction
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolynomialScaleLossTransport
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.MonomialField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.OrdinaryField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialRoom
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Coordinate atoms with full maps on a real chart context

Source: 11-counting.tex:838–862; 02-flags.tex:109–118,159–188; 04-calculus.tex:245–354.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

open Hilbert16.PacketCalculus in
/-- Polynomial maps carry the factor bounds of their input maps at every modulus.
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
private theorem polynomialScaleTransport {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (M : ∀ i, PreparedPacketEvaluationMap C (A.core i))
    (hM : ∀ i, PreparedScaleLossTransport (M i)) (p : PacketPolynomial s) :
    PreparedScaleLossTransport
      (Hilbert16.PacketCalculus.polyOrdinaryPreparedMap
        (Hilbert16.PacketCalculus.polySourceTuple A (fun i => (M i).toLoose)) p
        (fun i R => (M i).controlsSame R) (fun i => (M i).growthControlInvariant)) := by
  exact Hilbert16.PacketCalculus.polynomialScaleLossTransport A M hM p

/-- **Coordinate atoms.** A coordinate of the enlarged tuple, in its elementary flag form on the chart
(`H.elementary`), is a packet on the context's frame with a full map from the context carrying the
factor-transport sidecar.
Source: 11-counting.tex:838–862; 02-flags.tex:109–118,159–188; 04-calculus.tex:245–354. -/
theorem coordinateAtom_map_with_source
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (j : Fin ((a + n + extra) + T.added)) :
    ∃ Y : AtomicMapAtom X (.coordinate j),
      ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
        (p : RealPacketPolynomial s),
        Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe X.field
          (fun i => (leaf i).field) p.complex Y.field) ∧
        ∀ i : Fin s,
          (∃ (f : Space H.ordinaryCount → ℝ)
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
            C.field = (leaf i).field := by
  classical
  obtain ⟨c, ν, r, g, hsupport, hr, hg, hform⟩ := H.elementary j
  let Good := fun Q : LiteralPacketOn H.coordinates X.field =>
    Q.field.core.realDomain = X.field.core.realDomain ∧ PreparedScaleLossTransport Q.evalMap
  let Source := fun Q : LiteralPacketOn H.coordinates X.field =>
    (∃ (f : Space H.ordinaryCount → ℝ)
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
            C.field = Q.field
  have ordinary (f : Space H.ordinaryCount → ℝ)
      (hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain) :
      ∃ Q : LiteralPacketOn H.coordinates X.field, Good Q ∧
        (∀ x ∈ X.field.core.realDomain,
          Q.field.value x = f (fun l => x (Fin.castAdd H.freeCount l))) ∧ Source Q := by
    obtain ⟨Q, hQ, ha, hb, hl, hLift, hFree, hDom, hv, M, hM, hcutoff,
        U, V, hU, hKU, hV, hVreal, hroom, hf₀, hsource⟩ :=
      coordinateOrdinaryField_map_with_source H X f hf
    exact ⟨⟨Q, hQ, M, ha, hb, hl, hLift, hFree⟩, ⟨hDom, hM⟩,
      (fun x hx => hv x (by rwa [hDom])),
      Or.inl ⟨f, U, V, hf, hU, hKU, hV, hVreal, hroom, hf₀, hsource⟩⟩
  have monomial (γ : Space H.scaleCount) :
      ∃ Q : LiteralPacketOn H.coordinates X.field, Good Q ∧
        (∀ x ∈ X.field.core.realDomain,
          Q.field.value x = Real.exp (-(∑ l, γ l * H.coordinates.scale x l))) ∧ Source Q := by
    obtain ⟨Q, hQ, ha, hb, hl, hLift, hFree, hDom, hv, M, hM, N, C, hTaylor, hC⟩ :=
      coordinateMonomialField_map_with_construction H X γ
    exact ⟨⟨Q, hQ, M, ha, hb, hl, hLift, hFree⟩, ⟨hDom, hM⟩,
      (fun x hx => hv x (by rwa [hDom])), Or.inr ⟨γ, N, C, hTaylor, hC⟩⟩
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
  have hroom : poly.core.realDomain = X.field.core.realDomain :=
    polyOrdinaryTerminalCore_fullRoom tuple
      (fun i x hx => by
        change x ∈ (leaf (e.symm i)).field.core.realDomain
        rw [(hgood (e.symm i)).1]
        exact hx) p.complex
  have hscale : PreparedScaleLossTransport poly.evaluationMap :=
    polynomialScaleTransport tuple (fun i => (leaf' i).evalMap)
      (fun i => (hgood (e.symm i)).2) p.complex
  obtain ⟨Q, hQroom, hQscale, hQval, hQcore, hQrecipe⟩ :=
    polynomialFullRoomField_with_recipe H.coordinates X.field X.flag leaf' p poly hroom hscale
  refine ⟨{ field := Q.field
            flag := Q.flag
            cutoff_values := by
              intro hcutoff
              rw [hQcore]
              exact hcutoff
            backgroundAtlas := Q.backgroundAtlas
            background := Q.background
            logarithm := Q.logarithm
            lift := Q.lift
            free_domain := Q.free_domain
            input_room := fun x hx => by rwa [hQroom]
            value := ?_
            map := ⟨Q.evalMap, hQscale⟩ }, Fintype.card I, leaf', p, hQrecipe,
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

/-- A coordinate in elementary flag form has a full map from the context.
Source: 11-counting.tex:838–862; 02-flags.tex:109–118,159–188; 04-calculus.tex:245–354. -/
theorem coordinateAtom_map
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (j : Fin ((a + n + extra) + T.added)) :
    Nonempty (AtomicMapAtom X (.coordinate j)) := by
  obtain ⟨Y, _⟩ := coordinateAtom_map_with_source H X j
  exact ⟨Y⟩

end Hilbert16.RawPackets
