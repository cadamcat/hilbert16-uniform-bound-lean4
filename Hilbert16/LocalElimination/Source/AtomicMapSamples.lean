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
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.PolynomialMapSamples
import Hilbert16.LocalElimination.Source.CoordinateFieldMapSamples
import Hilbert16.LocalElimination.Source.ScaledOrdinaryMapSamples
import Hilbert16.PacketCalculus.Pending.PolynomialScaleLossTransport
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialAtomMap
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialRoom
import Hilbert16.RawPackets.Pending.CoordinateAtomMap
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # The atomic chart maps with their local sample transport -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.RawPacketCovers Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
open scoped Topology BigOperators

open private ordinaryAnalyticAtom_extension_open from
  Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
open private independentJet_eventuallyEq analytic_independentJet realAnalytic_complexExtension_open from
  Hilbert16.RawPackets.Pending.BoundedCallAtomFrame

/-- The coordinate packet keeps the local transports of its elementary factors. -/
theorem coordinateAtom_map_with_samples
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (j : Fin ((a + n + extra) + T.added)) :
    ∃ Y : AtomicMapAtom X (.coordinate j),
      Nonempty (MapSampleTransport Y.map.val.toLoose) ∧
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
    Q.field.core.realDomain = X.field.core.realDomain ∧ PreparedScaleLossTransport Q.evalMap ∧
      Nonempty (MapSampleTransport Q.evalMap.toLoose)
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
    obtain ⟨Q, hQ, ha, hb, hl, hLift, hFree, hDom, hv, M, hM, samples, hcutoff,
        U, V, hU, hKU, hV, hVreal, hroom, hf₀, hsource⟩ :=
      coordinateOrdinaryField_map_with_samples H X f hf
    exact ⟨⟨Q, hQ, M, ha, hb, hl, hLift, hFree⟩, ⟨hDom, hM, samples⟩,
      (fun x hx => hv x (by rwa [hDom])),
      Or.inl ⟨f, U, V, hf, hU, hKU, hV, hVreal, hroom, hf₀, hsource⟩⟩
  have monomial (γ : Space H.scaleCount) :
      ∃ Q : LiteralPacketOn H.coordinates X.field, Good Q ∧
        (∀ x ∈ X.field.core.realDomain,
          Q.field.value x = Real.exp (-(∑ l, γ l * H.coordinates.scale x l))) ∧ Source Q := by
    obtain ⟨Q, hQ, ha, hb, hl, hLift, hFree, hDom, hv, M, hM, samples, N, C, hTaylor, hC⟩ :=
      coordinateMonomialField_map_with_samples H X γ
    exact ⟨⟨Q, hQ, M, ha, hb, hl, hLift, hFree⟩, ⟨hDom, hM, samples⟩,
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
    polynomialScaleLossTransport tuple (fun i => (leaf' i).evalMap)
      (fun i => (hgood (e.symm i)).2.1) p.complex
  have transport : MapSampleTransport poly.evaluationMap.toLoose :=
    polynomialMapSamples tuple (fun i => (leaf' i).evalMap.toLoose) p.complex
      (fun i => (hgood (e.symm i)).2.2.some)
  obtain ⟨Q, hQroom, hQscale, samples, hQval, hQcore, hQrecipe⟩ :=
    polynomialFullRoomField_with_samples H.coordinates X.field X.flag leaf' p poly hroom hscale transport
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
            map := ⟨Q.evalMap, hQscale⟩ }, samples, Fintype.card I, leaf', p, hQrecipe,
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

/-- The affine exponential keeps the transports of its two factors. -/
theorem affineExponentialAtom_map_with_samples
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (c : ℝ) (v : Space ((a + n + extra) + T.added)) :
    ∃ Y : AtomicMapAtom X (.affineExponential c v),
      Nonempty (MapSampleTransport Y.map.val.toLoose) ∧
      ∃ (leaf : Fin 2 → LiteralPacketOn H.coordinates X.field)
        (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
        (C₁ : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
        N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
        C₁.field = (leaf 0).field ∧
        Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe X.field
          (fun i => (leaf i).field)
          ((.mul (.input 0) (.input 1) : RealPacketPolynomial 2).complex) Y.field) ∧
        ∃ (U : Set (ComplexSpace H.ordinaryCount)) (V : ComplexSpace H.ordinaryCount → ℂ)
          (f : Space H.ordinaryCount → ℝ),
          AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain ∧ IsOpen U ∧
          (∀ t ∈ Metric.closedBall H.point X.extension.radius,
            (fun j => (t j : ℂ)) ∈ U) ∧
          AnalyticOnNhd ℂ V U ∧
          (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
            t ∈ H.coordinates.ordinaryDomain ∧ V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
          (∀ x ∈ X.field.core.realDomain,
            (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
          ∃ hf₀ : AnalyticAt ℝ f H.point,
            OrdinaryFunctionSourceConstruction X.field U V f hf₀ (leaf 1).field := by
  classical
  have haff := H.affine
  unfold FlagAffine at haff
  choose cc r _hsupport hr hform using haff
  -- The exponent collects into dependent scales and an ordinary remainder.
  let γ : Space H.scaleCount := fun l => -(∑ j, v j * cc j l)
  let f : Space H.ordinaryCount → ℝ := fun t => Real.exp (c + ∑ j, v j * r j t)
  have hform' : ∀ j, ∀ x ∈ H.coordinates.domain, H.map x j =
      ∑ l, cc j l * H.coordinates.scale x l + r j (fun q => x (Fin.castAdd H.freeCount q)) :=
    fun j x hx => hform j x hx
  have hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain := by
    intro t ht
    have hsum : AnalyticAt ℝ (fun t => ∑ j, v j * r j t) t :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.fun_mul (hr j t ht)
    exact analyticAt_rexp.comp (analyticAt_const.fun_add hsum)
  obtain ⟨Q₁, hQ₁, ha₁, hb₁, hl₁, hLift₁, hFree₁, hDom₁, hv₁, M₁, hM₁, samples₁, N, C₁, hTaylor, hC₁⟩ :=
    coordinateMonomialField_map_with_samples H X γ
  obtain ⟨Q₂, hQ₂, ha₂, hb₂, hl₂, hLift₂, hFree₂, hDom₂, hv₂, M₂, hM₂, samples₂, hcutoff₂, U, V, hU, hKU, hV, hVreal, hroom₂, hf₀, hsource₂⟩ :=
    coordinateOrdinaryField_map_with_samples H X f hf
  let leaf₁ : LiteralPacketOn H.coordinates X.field :=
    ⟨Q₁, hQ₁, M₁, ha₁, hb₁, hl₁, hLift₁, hFree₁⟩
  let leaf₂ : LiteralPacketOn H.coordinates X.field :=
    ⟨Q₂, hQ₂, M₂, ha₂, hb₂, hl₂, hLift₂, hFree₂⟩
  let leaf : Fin 2 → LiteralPacketOn H.coordinates X.field := ![leaf₁, leaf₂]
  have hdom : ∀ i, (leaf i).field.core.realDomain = X.field.core.realDomain := by
    intro i
    fin_cases i
    · exact hDom₁
    · exact hDom₂
  have hscaleLeaf : ∀ i, PreparedScaleLossTransport (leaf i).evalMap := by
    intro i
    fin_cases i
    · exact hM₁
    · exact hM₂
  let p : RealPacketPolynomial 2 := .mul (.input 0) (.input 1)
  let tuple := literalPacketTuple leaf
  let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket tuple
    (fun i => (leaf i).evalMap.toLoose) p.complex X.field.data
    (fun i R => (leaf i).evalMap.controlsSame R)
    (fun i => (leaf i).evalMap.growthControlInvariant)
  have hroom : poly.core.realDomain = X.field.core.realDomain :=
    polyOrdinaryTerminalCore_fullRoom tuple
      (fun i x hx => by
        change x ∈ (leaf i).field.core.realDomain
        rw [hdom i]
        exact hx) p.complex
  have hscale : PreparedScaleLossTransport poly.evaluationMap :=
    polynomialScaleLossTransport tuple (fun i => (leaf i).evalMap) hscaleLeaf p.complex
  have leafSamples (i : Fin 2) : Nonempty (MapSampleTransport (leaf i).evalMap.toLoose) := by
    fin_cases i
    · exact samples₁
    · exact samples₂
  have transport : MapSampleTransport poly.evaluationMap.toLoose :=
    polynomialMapSamples tuple (fun i => (leaf i).evalMap.toLoose) p.complex
      (fun i => (leafSamples i).some)
  obtain ⟨Q, hQroom, hQscale, samples, hQval, hQcore, hQrecipe⟩ :=
    polynomialFullRoomField_with_samples H.coordinates X.field X.flag leaf p poly hroom hscale transport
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
            map := ⟨Q.evalMap, hQscale⟩ }, samples, leaf, γ, N, C₁, hTaylor, hC₁, hQrecipe,
    U, V, f, hf, hU, hKU, hV, hVreal, hroom₂, hf₀, hsource₂⟩
  intro x hx _
  rw [hQval x (by rwa [hQroom])]
  change Q₁.value x * Q₂.value x = Real.exp (c + ∑ j, v j * H.map x j)
  rw [hv₁ x (by rwa [hDom₁]), hv₂ x (by rwa [hDom₂])]
  have hxd := X.flag.domain hx
  have hmap : ∀ j, H.map x j = ∑ l, cc j l * H.coordinates.scale x l +
      r j (fun q => x (Fin.castAdd H.freeCount q)) := fun j => hform' j x hxd
  simp only [hmap, γ, f]
  rw [← Real.exp_add]
  congr 1
  have key : ∑ l, (∑ j, v j * cc j l) * H.coordinates.scale x l =
      ∑ j, v j * ∑ l, cc j l * H.coordinates.scale x l := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, mul_add, Finset.sum_add_distrib]
  rw [key]
  ring

/-- A bounded-clock call uses the actual map of its ordinary extension. -/
theorem boundedCallAtom_map_with_samples {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H) (i : Fin A.count) (j : Fin T.callCount)
    (word : List (Fin (T.call j).argumentCount)) (hi : A.atom i = .primitive j word)
    (hj : (H.input j).IsOrdinary) :
    ∃ Y : AtomicMapAtom X (.primitive j word),
      Nonempty (MapSampleTransport Y.map.val.toLoose) ∧
      ∃ arguments : Space H.ordinaryCount → Space (T.call j).argumentCount,
        AnalyticOnNhd ℝ arguments H.coordinates.ordinaryDomain ∧
        (∀ x ∈ H.coordinates.domain,
          (T.call j).arguments (H.map x) =
            arguments (fun l => x (Fin.castAdd H.freeCount l))) ∧
        ∃ room : Set (Space (T.call j).argumentCount), IsOpen room ∧
          (∀ t ∈ H.coordinates.ordinaryDomain, arguments t ∈ room) ∧
          ∃ extension : Space (T.call j).argumentCount → ℝ,
            AnalyticOnNhd ℝ extension room ∧
            Set.EqOn extension (T.call j).primitive.kernel.transfer
              (room ∩ (T.call j).primitive.kernel.domain) ∧
            ∃ (D : Set (Space H.ordinaryCount)) (g : Space H.ordinaryCount → ℝ),
              D = H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room ∧
              g = (fun t => independentJet word extension (arguments t)) ∧
              IsOpen D ∧ AnalyticOnNhd ℝ g D ∧
              ∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧
                (∀ t ∈ D, (fun l => (t l : ℂ)) ∈ U) ∧
                AnalyticOnNhd ℂ Gc U ∧
                (∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
                  t ∈ D ∧ Gc (fun l => (t l : ℂ)) = (g t : ℂ)) ∧
                (∀ x ∈ X.field.core.realDomain,
                  (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U) ∧
                ∃ hf₀ : AnalyticAt ℝ g H.point,
                  OrdinaryFunctionSourceConstruction X.field U Gc g hf₀ Y.field := by
  classical
  cases hin : H.input j with
  | primitive input identity =>
      rw [hin] at hj
      simp only [Hilbert16.Blueprint.TerminalCallFlagInput.IsOrdinary] at hj
  | ordinary arguments analytic identity room room_open argsInRoom extension extension_analytic
      extension_identity =>
    -- the ordinary points of the chart whose arguments lie in the room of the extension
    let D : Set (Space H.ordinaryCount) :=
      H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room
    have hDopen : IsOpen D :=
      analytic.continuousOn.isOpen_inter_preimage H.coordinates.ordinary_open room_open
    -- the call's analytic extension, as a function of the ordinary coordinates
    let g : Space H.ordinaryCount → ℝ :=
      fun t => independentJet word extension (arguments t)
    have hganalytic : AnalyticOnNhd ℝ g D := by
      intro t ht
      exact AnalyticAt.comp (g := independentJet word extension) (f := arguments) (x := t)
        (analytic_independentJet word _
          (extension_analytic (arguments t) ht.2))
        (analytic t ht.1)
    -- a holomorphic extension of `g` on an open set containing the ordinary points of `D`
    obtain ⟨U, Gc, hUopen, hDU, hGanalytic, hGreal⟩ :=
      realAnalytic_complexExtension_open hDopen hganalytic
    have hGdiff : DifferentiableOn ℂ Gc U := hGanalytic.differentiableOn
    have hreal : ∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
        Gc (fun l => (t l : ℂ)) = (g t : ℂ) := fun t ht => (hGreal t ht).2
    -- the complexified ordinary part of every real point of the context lies in `U`
    have hroom : ∀ x ∈ X.field.core.realDomain,
        (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U := by
      intro x hx
      have hxr := X.room x hx
      exact hDU (fun l => x (Fin.castAdd H.freeCount l))
        ⟨H.roomOrdinary_subset hxr.1, argsInRoom _ (H.roomOrdinary_subset hxr.1)⟩
    -- the frame of the context is kept, with the holomorphic value `g` on the context
    obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, samples, hQcutoff, hf₀, hsource⟩ :=
      Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_map_samples X.field H.coordinates X.flag U hUopen Gc
        hGdiff g hreal hroom
    refine ⟨{ field := Q
              flag := hQflag
              cutoff_values := hQcutoff
              backgroundAtlas := hQatlas
              background := hQbg
              logarithm := hQlog
              lift := hQlift
              free_domain := hQfree
              input_room := fun x hx => by rw [hQdom]; exact hx
              value := ?_
              map := ⟨M, hM⟩ }, samples, arguments, analytic, identity, room, room_open,
      argsInRoom, extension, extension_analytic, extension_identity, D, g, rfl, rfl,
      hDopen, hganalytic, U, Gc, hUopen, hDU, hGanalytic, hGreal, hroom, hf₀, hsource⟩
    intro x hx hsel
    have hxr := X.room x hx
    have hxd : x ∈ H.coordinates.domain :=
      ⟨H.roomOrdinary_subset hxr.1, H.roomFree_subset hxr.2⟩
    -- at a selected point the call's arguments lie in the kernel domain
    have hreg := A.regular i (H.map x) (H.target_room x hxr.1 hxr.2 hsel)
    rw [hi] at hreg
    -- the arguments of the ordinary part of `x` lie in the open set `room ∩ kernel.domain`
    have hp : arguments (fun l => x (Fin.castAdd H.freeCount l)) ∈
        room ∩ (T.call j).primitive.kernel.domain := by
      refine ⟨argsInRoom _ (H.roomOrdinary_subset hxr.1), ?_⟩
      rw [← identity x hxd]
      exact hreg
    -- there the extension agrees with the kernel transfer, so their independent jets agree
    have hnhds : extension =ᶠ[𝓝 (arguments (fun l => x (Fin.castAdd H.freeCount l)))]
        (T.call j).primitive.kernel.transfer :=
      Filter.eventually_of_mem
        ((room_open.inter (T.call j).primitive.kernel.domain_open).mem_nhds hp)
        (fun y hy => extension_identity hy)
    have h1 := hQval x (by rw [hQdom]; exact hx)
    rw [h1]
    show independentJet word extension (arguments (fun l => x (Fin.castAdd H.freeCount l))) =
      independentJet word (T.call j).primitive.kernel.transfer ((T.call j).arguments (H.map x))
    rw [identity x hxd]
    exact (independentJet_eventuallyEq word hnhds).eq_of_nhds

/-- An ordinary analytic atom uses the map of its composed extension. -/
theorem ordinaryAnalyticAtom_map_with_samples {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicMapContext H) (ar : ℕ) (op : BoundedAnalyticOperation ar)
    (slot : Fin ar → Fin ((a + n + extra) + T.added))
    (hargs : ∃ args : Space H.ordinaryCount → Space ar,
      AnalyticOnNhd ℝ args H.coordinates.ordinaryDomain ∧
      (∀ x ∈ H.coordinates.domain, args (fun j => x (Fin.castAdd H.freeCount j)) =
        fun j => H.map x (slot j)) ∧
      ∀ t ∈ H.coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius) :
    ∃ Y : AtomicMapAtom X (.ordinaryAnalytic ar op slot),
      Nonempty (MapSampleTransport Y.map.val.toLoose) ∧
      ∃ args : Space H.ordinaryCount → Space ar,
        AnalyticOnNhd ℝ args H.coordinates.ordinaryDomain ∧
        (∀ x ∈ H.coordinates.domain, args (fun j => x (Fin.castAdd H.freeCount j)) =
          fun j => H.map x (slot j)) ∧
        (∀ t ∈ H.coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius) ∧
        ∃ (U : Set (ComplexSpace H.ordinaryCount))
          (Gc : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧ DifferentiableOn ℂ Gc U ∧
          (∀ t ∈ H.coordinates.ordinaryDomain, (fun j => (t j : ℂ)) ∈ U) ∧
          (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
            t ∈ H.coordinates.ordinaryDomain ∧
              Gc (fun j => (t j : ℂ)) = (op.value (args t) : ℂ)) ∧
          (∀ x ∈ X.field.core.realDomain,
            (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
          ∃ hf₀ : AnalyticAt ℝ (fun t => op.value (args t)) H.point,
            OrdinaryFunctionSourceConstruction X.field U Gc
              (fun t => op.value (args t)) hf₀ Y.field := by
  obtain ⟨args, hanal, hmap, hball⟩ := hargs
  -- the components of the arguments are real-analytic on the ordinary domain
  have hcomp : ∀ j : Fin ar, AnalyticOnNhd ℝ (fun t => args t j) H.coordinates.ordinaryDomain :=
    fun j t ht => analyticAt_pi_iff.mp (hanal t ht) j
  -- holomorphic extensions of the components, of the zero function (to force the ordinary
  -- domain even when there are no components), and of the bounded analytic operation
  choose Wj Vj hWj hWjD hVj hVjReal using
    fun j : Fin ar => ordinaryAnalyticAtom_extension_open H.coordinates.ordinary_open (hcomp j)
  obtain ⟨W0, V0, hW0, hW0D, -, hW0real⟩ :=
    ordinaryAnalyticAtom_extension_open H.coordinates.ordinary_open
      (f := fun _ => (0 : ℝ)) analyticOnNhd_const
  obtain ⟨Wop, Vop, hWop, hWopD, hVop, hVopReal⟩ :=
    ordinaryAnalyticAtom_extension_open Metric.isOpen_ball op.analytic
  -- the complex argument map and the open set on which the composed function is defined
  let Wa : Set (Fin H.ordinaryCount → ℂ) := W0 ∩ ⋂ j, Wj j
  have hWa : IsOpen Wa := hW0.inter (isOpen_iInter_of_finite fun j => hWj j)
  let Va : (Fin H.ordinaryCount → ℂ) → (Fin ar → ℂ) := fun z j => Vj j z
  have hVa : AnalyticOnNhd ℂ Va Wa := by
    intro z hz
    refine analyticAt_pi_iff.mpr fun j => ?_
    exact hVj j z (Set.mem_iInter.mp hz.2 j)
  let U : Set (Fin H.ordinaryCount → ℂ) := Wa ∩ Va ⁻¹' Wop
  have hU : IsOpen U := hVa.continuousOn.isOpen_inter_preimage hWa hWop
  let G : (Fin H.ordinaryCount → ℂ) → ℂ := fun z => Vop (Va z)
  have hG : DifferentiableOn ℂ G U :=
    (AnalyticOnNhd.comp hVop (hVa.mono Set.inter_subset_left) (fun z hz => hz.2)).differentiableOn
  -- on the ordinary domain, the complexified arguments are the extensions of the real arguments
  have hkey : ∀ t ∈ H.coordinates.ordinaryDomain, (fun i => (t i : ℂ)) ∈ Wa ∧
      Va (fun i => (t i : ℂ)) = fun j => ((args t j : ℝ) : ℂ) := by
    intro t ht
    refine ⟨⟨hW0D t ht, Set.mem_iInter.mpr fun j => hWjD j t ht⟩, ?_⟩
    funext j
    exact (hVjReal j t (hWjD j t ht)).2
  have hinΩ : ∀ t : Space H.ordinaryCount, (fun i => (t i : ℂ)) ∈ Wa →
      t ∈ H.coordinates.ordinaryDomain := fun t ht => (hW0real t ht.1).1
  -- the real identity: the composed holomorphic function is the real operation of the arguments
  have hreal : ∀ t : Space H.ordinaryCount, (fun i => (t i : ℂ)) ∈ U →
      G (fun i => (t i : ℂ)) = ((op.value (args t) : ℝ) : ℂ) := by
    intro t ht
    have htΩ := hinΩ t ht.1
    have hmemop : (fun i => ((args t i : ℝ) : ℂ)) ∈ Wop := by
      have h : Va (fun i => (t i : ℂ)) ∈ Wop := ht.2
      rwa [(hkey t htΩ).2] at h
    show Vop (Va (fun i => (t i : ℂ))) = _
    rw [(hkey t htΩ).2]
    exact (hVopReal (args t) hmemop).2
  -- the complexified ordinary part of every real point of the domain lies in `U`
  have hroomU : ∀ t ∈ H.coordinates.ordinaryDomain, (fun i => (t i : ℂ)) ∈ U := by
    intro t ht
    refine ⟨(hkey t ht).1, ?_⟩
    show Va (fun i => (t i : ℂ)) ∈ Wop
    rw [(hkey t ht).2]
    exact hWopD (args t) (Metric.ball_subset_ball (by linarith [op.radius_positive]) (hball t ht))
  have hroom : ∀ x ∈ X.field.core.realDomain,
      (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U := by
    intro x hx
    exact hroomU _ (H.roomOrdinary_subset (X.room x hx).1)
  -- the frame of the context is kept, with the holomorphic value on the context
  obtain ⟨Q, hQflag, hQatlas, hQbg, hQlog, hQlift, hQfree, hQdom, hQval, M, hM, samples, hQcutoff, hf₀, hsource⟩ :=
    Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_map_samples X.field H.coordinates X.flag U hU G hG
      (fun t => op.value (args t)) hreal hroom
  refine ⟨{ field := Q
            flag := hQflag
            cutoff_values := hQcutoff
            backgroundAtlas := hQatlas
            background := hQbg
            logarithm := hQlog
            lift := hQlift
            free_domain := hQfree
            input_room := fun x hx => by rw [hQdom]; exact hx
            value := ?_
            map := ⟨M, hM⟩ }, samples, args, hanal, hmap, hball, U, G, hU, hG, hroomU,
    (fun t ht => ⟨hinΩ t ht.1, hreal t ht⟩), hroom, hf₀, hsource⟩
  intro x hx _
  have hxd : x ∈ H.coordinates.domain :=
    ⟨H.roomOrdinary_subset (X.room x hx).1, H.roomFree_subset (X.room x hx).2⟩
  have h1 := hQval x (by rw [hQdom]; exact hx)
  have h2 := hmap x hxd
  rw [h1, h2]
  rfl

#print axioms coordinateAtom_map_with_samples
#print axioms affineExponentialAtom_map_with_samples
#print axioms boundedCallAtom_map_with_samples
#print axioms ordinaryAnalyticAtom_map_with_samples

end Hilbert16.RawPackets
