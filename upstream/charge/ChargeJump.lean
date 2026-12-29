module

public import ChargeMomentum
public import PilotWordBoost

@[expose] public section

/-! The weak jump at one field. This uses the real commutator identity in
external momentum tests with the chosen field at the origin. Deriving
that identity from the local operator hypothesis is a separate step. -/
open MeasureTheory Set Filter Topology Function
open scoped Real InnerProductSpace
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Residual Profile Tube Tensor SchwartzIntegral
variable {n : ℕ}

lemma integrated_functional {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : H4 → SchwartzMap P ℂ} (h : SummableTests volume F)
    (W : SchwartzMap P ℂ →L[ℂ] ℂ) : Integrable (fun v => W (F v)) := by
  let p := (normSeminorm ℂ ℂ).comp W.toLinearMap
  have hp : Continuous p := W.continuous.norm
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ P ℂ) p hp
  have hw (f : SchwartzMap P ℂ) : ‖W f‖ ≤ (C:ℝ) * s.sup (fam (P := P)) f := hc f
  exact ((sup_int h s).2.const_mul (C : ℝ)).mono'
    (W.continuous.comp h.cont).aestronglyMeasurable (ae_of_all _ fun v => hw _)

lemma reading_integrable (i : Fin n) (before : Bool) (φ : Corr.SpaceTest)
    {A : Form (Points n)} (ha : A ∈ Residual.interior (Cone.cone n))
    {W : Dist (n+1)} (hw : Carriers.OnCompact (causal (n+1)) W) :
    ∀ᶠ s in 𝓝[>] 0, Integrable (fun v => φ v * reading W i before A s v) := by
  filter_upwards [(outer_limit i before A).eventually
    ((interior_open _).mem_nhds ha),self_mem_nhdsWithin,short_interior i before ha]
    with s hs h0 hshort
  let K := wave (offset i before) (sign before) (waves (frequency false))
  have hp (v p) : (K v p).re = 0 :=
    waves_re (frequency false) v (transfer (offset i before) (sign before) p)
  have h := translated_tests (product_interior hs (Boundary.scale_interior clock_interior h0))
    hp φ volume
  apply (integrated_functional h (isolate i.succ W)).congr
  filter_upwards with v
  rw [_root_.map_smul,smul_eq_mul]
  exact congrArg (φ v * ·) (isolate_packet i.succ hw (hshort v))

def impulse (k : Option (Fin n)) : Points n :=
  fun j => (if k = some j then 1 else 0,0)

lemma impulse_form (k : Option (Fin n)) :
    Cone.exponent n (impulse k) = clock.comp (pick k) := by
  ext1 p
  rw [ContinuousLinearMap.comp_apply,clock_apply]
  cases k with
  | none =>
    have he : impulse (n := n) none = 0 := by funext j; simp [impulse]
    simp [he,pick]
  | some i =>
    change _ = -(↑(p i).1 : ℂ)
    apply Complex.ext <;>
      simp [Cone.exponent_re,Cone.exponent_im,Cone.temporal,Cone.positional,
        impulse,Pairing.dot,ite_mul]

/-- Increasing the time of event i lengthens the incoming gap and
shortens the outgoing one. At the last event there is no second term. -/
def direction (i : Fin n) := impulse (some i) - impulse (next i)

def wickTime (i : Fin n) := Cone.exponent n (direction i)
def realTime (i : Fin n) := (-Complex.I) • wickTime i

lemma wick_apply (i : Fin n) (p : Points n) :
    wickTime i p = -(↑(neighbor i true p 0).1 : ℂ) + ↑(neighbor i false p 0).1 := by
  rw [wickTime,direction,map_sub,impulse_form,impulse_form,
    sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,clock_apply,clock_apply,sub_neg_eq_add]
  rfl

lemma real_apply (i : Fin n) (p : Points n) :
    realTime i p = Complex.I * ((↑(neighbor i true p 0).1 : ℂ) - ↑(neighbor i false p 0).1) := by
  rw [realTime,smul_apply,smul_eq_mul,wick_apply]
  ring

lemma derivative (W : Dist n) (i : Fin n) {y : Points n} (hy : y ∈ positive n) :
    HasDerivAt (fun t : ℝ => value W (y + t • direction i))
      (W (Joint.mult (wickTime i) (euclideanTest y))) 0 := by
  have hz : (↑(0 : ℝ) : ℂ) ∈ Residual.domain (Cone.cone n)
      (Cone.exponent n y) (Cone.exponent n (direction i)) := by
    rw [Residual.domain,mem_preimage,← Cone.affine,zero_smul,add_zero]
    exact Cone.damping hy
  have hd := (line_analytic W _ hz).differentiableAt.hasDerivAt.comp_ofReal
  rw [Joint.line_deriv W hz,← Cone.affine,zero_smul,add_zero] at hd
  simp only [value,euclideanTest,Cone.affine]
  exact hd

/-- Real commutator with the distinguished point fixed at the origin.
Only the test in the remaining momentum variables is quantified here.
All three distributions are arbitrary. -/
def RealLaw (U V : Dist (n+1)) (W : Dist n) (i : Fin n) (φ : Corr.SpaceTest) : Prop :=
  ∀ f : RawTest n,
    Complex.I * (U (limitTest i true φ f) - V (limitTest i false φ f)) =
      W (Joint.mult (realTime i) f)

lemma RealLaw.wick {U V : Dist (n+1)} {W : Dist n} {i : Fin n} {φ : Corr.SpaceTest}
    (h : RealLaw U V W i φ) (f : RawTest n) :
    U (limitTest i true φ f) - V (limitTest i false φ f) = -W (Joint.mult (wickTime i) f) := by
  have he : Joint.mult (realTime i) f = (-Complex.I) • Joint.mult (wickTime i) f := by
    apply SchwartzMap.ext
    intro p
    rw [Joint.mult_apply,realTime,smul_apply,smul_eq_mul,
      smul_apply,smul_eq_mul,Joint.mult_apply]
    ring
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [h f,he,_root_.map_smul,smul_eq_mul,neg_mul,mul_neg]

theorem weak_jump {U V : Dist (n+1)} {W : Dist n} {i : Fin n} {φ : Corr.SpaceTest}
    (h : RealLaw U V W i φ) (hu : Carriers.OnCompact (causal (n+1)) U)
    (hv : Carriers.OnCompact (causal (n+1)) V) {y : Points n} (hy : y ∈ positive n) :
    Tendsto (fun s => ∫ v, φ v * (reading U i true (Cone.exponent n y) s v -
      reading V i false (Cone.exponent n y) s v)) (𝓝[>] 0)
      (𝓝 (-deriv (fun t : ℝ => value W (y + t • direction i)) 0)) := by
  have ha := Cone.damping hy
  have hl := (reading_limit i true φ ha hu).sub (reading_limit i false φ ha hv)
  rw [(derivative W i hy).deriv,← h.wick]
  apply hl.congr'
  filter_upwards [reading_integrable i true φ ha hu,reading_integrable i false φ ha hv]
    with s h₁ h₂
  simp only [← integral_sub h₁ h₂,mul_sub]

open Wightman
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {L : Type} [AddCommGroup L] [Module ℂ L] {d : Last.Data E} {F : System d L}

def prior (a : Fin n → L) (i : Fin n) (T : L) : Fin (n+1) → L :=
  Fin.insertNth (α := fun _ => L) i.castSucc T a

def later (a : Fin n → L) (i : Fin n) (T : L) : Fin (n+1) → L :=
  Fin.insertNth (α := fun _ => L) i.succ T a

/-- With the ordered scalar distributions built from the fields, the
spectral support needed by the weak jump is a theorem. -/
theorem system_jump (hw : F.Fixed) (a : Fin n → L) (i : Fin n) (T : L) (φ : Corr.SpaceTest)
    (h : RealLaw (F.scalar (prior a i T)) (F.scalar (later a i T)) (F.scalar a) i φ)
    {y : Points n} (hy : y ∈ positive n) :
    Tendsto (fun s => ∫ v, φ v *
      (reading (F.scalar (prior a i T)) i true (Cone.exponent n y) s v -
       reading (F.scalar (later a i T)) i false (Cone.exponent n y) s v)) (𝓝[>] 0)
      (𝓝 (-deriv (fun t : ℝ => value (F.scalar a) (y + t • direction i)) 0)) :=
  weak_jump h (System.support hw _ d.o.Ω) (System.support hw _ d.o.Ω) hy

end SpinGap.Pilot.ChargeBoundary
