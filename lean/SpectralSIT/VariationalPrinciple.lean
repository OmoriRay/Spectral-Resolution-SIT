import SpectralSIT.ConjugationGram

namespace SpectralSIT
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {K I T P : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Both real lengths and unbounded sampled sequences are allowed. -/
structure Lengths (T K : Type) [LT K] where
  value : T → K
  unbounded : ∀ b, ∃ t, b < value t

def realLengths (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] : Lengths K K :=
  ⟨id, fun b => ⟨b + 1, by simp only [id_eq]; grind⟩⟩

def natLengths (K : Type) [Field K] [LT K] [Archimedean K] : Lengths Nat K :=
  ⟨fun n => (n : K), Archimedean.unbounded⟩

omit [Field K] [OrderedRing K] in
theorem beyond (L : Lengths T K) (a b : K) :
    ∃ t, a < L.value t ∧ b < L.value t := by
  rcases (Std.le_total : a ≤ b ∨ b ≤ a) with h | h
  · obtain ⟨t, ht⟩ := L.unbounded b
    exact ⟨t, Std.lt_of_le_of_lt h ht, ht⟩
  · obtain ⟨t, ht⟩ := L.unbounded a
    exact ⟨t, ht, Std.lt_of_le_of_lt h ht⟩

/-- Remove the error after fixing all other parameters. -/
theorem remove_error (L : Lengths T K) {x d C start : K}
    (h : ∀ t, start ≤ L.value t → x ≤ d + C / L.value t) : x ≤ d := by
  apply Classical.byContradiction
  intro hn
  have gap : 0 < x - d := by grind
  obtain ⟨t, ht, ht'⟩ := beyond L start (C / (x - d))
  obtain ⟨u, hu, hu'⟩ := beyond L 0 (L.value t)
  have h₁ := h u (Std.le_of_lt (Std.lt_trans ht hu'))
  have h₂ : C / L.value u < x - d := by
    rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ hu,
      CommSemiring.mul_comm]
    have hh := Std.lt_trans ht' hu'
    rwa [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ gap] at hh
  grind

section Series

/-- Remove duplicates without requiring decidable equality on the spectrum. -/
theorem finite_support (xs : List I) :
    ∃ ys : List I, ys.Nodup ∧ ∀ i, i ∈ ys ↔ i ∈ xs := by
  induction xs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, mem⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys, nd, fun i => ?_⟩
      rw [List.mem_cons, ← mem]
      exact ⟨Or.inr, fun e => e.elim (fun he => he.symm ▸ h) id⟩
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨h, nd⟩, fun i => by simp [mem]⟩

theorem symmetric_cover (σ : Reflection I) (xs : List I) :
    ∃ F, F.Nodup ∧ Symmetric σ F ∧ ∀ i, i ∈ xs → i ∈ F := by
  obtain ⟨F, nd, mem⟩ := finite_support (xs ++ xs.map σ.neg)
  simp only [List.mem_append, List.mem_map] at mem
  refine ⟨F, nd, ?_, fun i hi => (mem i).mpr (.inl hi)⟩
  intro i hi
  apply (mem _).mpr
  rcases (mem i).mp hi with h | ⟨j, hj, rfl⟩
  · exact .inr ⟨i, h, rfl⟩
  · exact .inl (by rwa [σ.twice])

def PartialSums (f : I → K) (v : K) : Prop :=
  ∃ F : List I, F.Nodup ∧ total F f = v

/-- Every finite subsum, not just a chosen exhaustion, is controlled. -/
theorem finite_to_infinite (σ : Reflection I) {f : I → K} (pos : ∀ i, 0 ≤ f i)
    {E : K} (bound : ∀ F : List I, F.Nodup → Symmetric σ F → total F f ≤ E) :
    ∀ v, PartialSums f v → v ≤ E := by
  rintro _ ⟨xs, nd, rfl⟩
  obtain ⟨F, hd, hs, sub⟩ := symmetric_cover σ xs
  exact Std.le_trans (total_subset pos nd sub) (bound F hd hs)

/-- Net convergence over finite sets directed by inclusion. -/
theorem sums_converge {f : I → K} (pos : ∀ i, 0 ≤ f i)
    {u : K} (hu : IsLUB (PartialSums f) u) (ε : K) (he : 0 < ε) :
    ∃ F : List I, F.Nodup ∧ ∀ G : List I, G.Nodup → (∀ i, i ∈ F → i ∈ G) →
      u - ε < total G f ∧ total G f ≤ u := by
  have ex : ∃ v, PartialSums f v ∧ u - ε < v := by
    apply Classical.byContradiction
    intro hn
    have h := hu.2 (u - ε) (fun x hx =>
      Classical.byContradiction fun h => hn ⟨x, hx, Std.not_le.mp h⟩)
    grind
  obtain ⟨_, ⟨F, hd, rfl⟩, h⟩ := ex
  exact ⟨F, hd, fun G hg sub =>
    ⟨Std.lt_of_lt_of_le h (total_subset pos hd sub), hu.1 _ ⟨G, hg, rfl⟩⟩⟩

/-- One (m,u) block, with the character separated from the remaining coordinates.
The weight is r_m(u)/(2 d_m), allowing zero. -/
structure SpectralBlock (K : Type) [Field K] [LE K] where
  weight : K
  nonneg : 0 ≤ weight
  character : Complex K
  rest : List (Complex K)

def SpectralBlock.charTerm (z : SpectralBlock K) : K := z.weight * z.character.normSq
def SpectralBlock.fullTerm (z : SpectralBlock K) : K :=
  z.weight * (z.character.normSq + total z.rest Complex.normSq)

theorem block_bounds (z : SpectralBlock K) :
    0 ≤ z.charTerm ∧ z.charTerm ≤ z.fullTerm := by
  refine ⟨OrderedRing.mul_nonneg z.nonneg z.character.normSq_nonneg, ?_⟩
  apply OrderedRing.mul_le_mul_of_nonneg_left _ z.nonneg
  have := total_nonneg z.rest Complex.normSq_nonneg
  grind

/-- P is the type of regular profiles. The analytic input is the finite
comparison *with error*, prior to either limit in §5. -/
structure SITFramework (P I K : Type) [Field K] [LE K] [LT K] where
  reflection : Reflection I
  data : P → I → SpectralBlock K
  energy : P → K → K
  comparison : ∀ p s, 0 < s → ∀ F : List I, F.Nodup → Symmetric reflection F →
    ∃ C start : K, ∀ L : K, start ≤ L →
      total F (fun i => (data p i).fullTerm) ≤ energy p s + C / L

theorem spectral_lower_bound [OrderComplete K] (A : SITFramework P I K)
    (p : P) (s : K) (hs : 0 < s) :
    ∃ full char : K,
      IsLUB (PartialSums fun i => (A.data p i).fullTerm) full ∧
      IsLUB (PartialSums fun i => (A.data p i).charTerm) char ∧
      char ≤ full ∧ full ≤ A.energy p s := by
  let f := fun i => (A.data p i).fullTerm
  let g := fun i => (A.data p i).charTerm
  have hgf : ∀ i, g i ≤ f i := fun i => (block_bounds _).2
  have pos : ∀ i, 0 ≤ f i := fun i => Std.le_trans (block_bounds _).1 (hgf i)
  have bound : ∀ x, PartialSums f x → x ≤ A.energy p s := by
    apply finite_to_infinite A.reflection pos
    intro F nd sym
    obtain ⟨C, start, h⟩ := A.comparison p s hs F nd sym
    exact remove_error (realLengths K) (C := C) (start := start) h
  obtain ⟨u, hu⟩ := OrderComplete.lub (PartialSums f) ⟨0, [], .nil, rfl⟩ ⟨_, bound⟩
  have upper : ∀ x, PartialSums g x → x ≤ u := by
    rintro _ ⟨F, nd, rfl⟩
    exact Std.le_trans (total_mono F hgf) (hu.1 _ ⟨F, nd, rfl⟩)
  obtain ⟨v, hv⟩ := OrderComplete.lub (PartialSums g) ⟨0, [], .nil, rfl⟩ ⟨_, upper⟩
  exact ⟨u, v, hu, hv, hv.2 _ upper, hu.2 _ bound⟩

end Series

section Variational

/-- The trial is chosen before the width. No minimizer or extremum is an input. -/
structure RegularEnergyModel (P T K : Type) [Field K] [LE K] [LT K] where
  admissible : P → Prop
  energy : P → K → K
  D : K
  lengths : Lengths T K
  trial : T → P
  C : K
  start : K
  lower : ∀ p, admissible p → ∀ s, 0 < s → D ≤ energy p s
  approx : ∀ t, start ≤ lengths.value t →
    admissible (trial t) ∧ ∀ s, 0 < s → energy (trial t) s ≤ D + C / lengths.value t

namespace RegularEnergyModel
variable (M : RegularEnergyModel P T K)

def atWidth (s x : K) : Prop := ∃ p, M.admissible p ∧ M.energy p s = x
def widths (p : P) (x : K) : Prop := ∃ s, 0 < s ∧ M.energy p s = x
def suprema (u : K) : Prop := ∃ p, M.admissible p ∧ IsLUB (M.widths p) u

/-- Upper bounds for individual profiles. This also handles an unbounded
profile, whose extended supremum is +∞ and imposes no finite restriction. -/
def ceilings (u : K) : Prop :=
  ∃ p, M.admissible p ∧ ∀ s, 0 < s → M.energy p s ≤ u

theorem uniform_squeeze (s : K) (hs : 0 < s) :
    IsGLB (M.atWidth s) M.D ∧ IsGLB M.ceilings M.D := by
  constructor
  · constructor
    · rintro _ ⟨p, hp, rfl⟩
      exact M.lower p hp s hs
    · intro b hb
      apply remove_error M.lengths (C := M.C) (start := M.start)
      intro t ht
      obtain ⟨hp, hu⟩ := M.approx t ht
      exact Std.le_trans (hb _ ⟨_, hp, rfl⟩) (hu s hs)
  · constructor
    · rintro u ⟨p, hp, hu⟩
      exact Std.le_trans (M.lower p hp s hs) (hu s hs)
    · intro b hb
      apply remove_error M.lengths (C := M.C) (start := M.start)
      intro t ht
      exact hb _ ⟨M.trial t, M.approx t ht⟩

/-- The family of actual least upper bounds is coinitial in the ceilings. -/
theorem variational_principle [OrderComplete K] (s : K) (hs : 0 < s) :
    IsGLB (M.atWidth s) M.D ∧ IsGLB M.suprema M.D := by
  obtain ⟨fixed, uniform⟩ := M.uniform_squeeze s hs
  refine ⟨fixed, ?_, ?_⟩
  · rintro u ⟨p, hp, hu⟩
    exact uniform.1 u ⟨p, hp, fun v hv => hu.1 _ ⟨v, hv, rfl⟩⟩
  · intro b hb
    apply uniform.2
    rintro u ⟨p, hp, upper⟩
    have h : ∀ x, M.widths p x → x ≤ u := by
      rintro _ ⟨v, hv, rfl⟩
      exact upper v hv
    obtain ⟨v, hv⟩ := OrderComplete.lub (M.widths p)
      ⟨_, s, hs, rfl⟩ ⟨u, h⟩
    exact Std.le_trans (hb v ⟨p, hp, hv⟩) (hv.2 u h)

end RegularEnergyModel

/-- §6, with indices restricted to the prescribed coordinates. T can be
the subtype of lengths at which the finite Gram matrices are invertible.
The two error estimates concern the trial cost and coefficient perturbation
separately. The trial is evaluated before its coefficients are solved for. -/
structure GramFamily (P T I K : Type) [Field K] [LE K] [LT K] (σ : Reflection I)
    (c : Fix σ K) where
  indices : List I
  weight : I → K
  lengths : Lengths T K
  observe : P → Coeff I K
  energy : P → K → K
  system : T → GramSystem σ K
  trial : T → Fix σ K → P
  evaluation : ∀ t β, observe (trial t β) = (system t).G β.val
  comparison : ∀ p s, 0 < s → quadratic indices weight (observe p) ≤ energy p s
  start : K
  C₁ : K
  C₂ : K
  cost : ∀ t, start ≤ lengths.value t → ∀ β : Fix σ K, (system t).G β.val = c.val →
    ∀ s, 0 < s → energy (trial t β) s ≤ quadratic indices weight β.val + C₁ / lengths.value t
  perturbation : ∀ t, start ≤ lengths.value t →
    quadratic indices weight ((system t).inv c.val) ≤
      quadratic indices weight c.val + C₂ / lengths.value t

variable {σ : Reflection I} {c : Fix σ K}

def GramFamily.model (A : GramFamily P T I K σ c) : RegularEnergyModel P T K where
  admissible p := A.observe p = c.val
  energy := A.energy
  D := quadratic A.indices A.weight c.val
  lengths := A.lengths
  trial t := A.trial t (restrictFix (inverse_commutes (A.system t)) c)
  start := A.start
  C := A.C₁ + A.C₂
  lower p hp s hs := by
    rw [← hp]
    exact A.comparison p s hs
  approx t ht := by
    let β := restrictFix (inverse_commutes (A.system t)) c
    have solved : (A.system t).G β.val = c.val := (A.system t).right _
    refine ⟨(A.evaluation t β).trans solved, fun s hs => ?_⟩
    apply Std.le_trans (A.cost t ht β solved s hs)
    have h : quadratic A.indices A.weight β.val ≤
        quadratic A.indices A.weight c.val + A.C₂ / A.lengths.value t := A.perturbation t ht
    simp only [Field.div_eq_mul_inv] at h ⊢
    grind

theorem gram_variational [OrderComplete K] (A : GramFamily P T I K σ c)
    (s : K) (hs : 0 < s) :
    IsGLB (fun x => ∃ p, A.observe p = c.val ∧ A.energy p s = x)
      (quadratic A.indices A.weight c.val) ∧
    IsGLB (fun u => ∃ p, A.observe p = c.val ∧
      IsLUB (fun x => ∃ v, 0 < v ∧ A.energy p v = x) u)
      (quadratic A.indices A.weight c.val) :=
  A.model.variational_principle s hs

end Variational

section Multiplicity

/-- Both endpoints are open, so a half-integer tie is never rounded. -/
def WithinHalf (x : K) (n : Nat) : Prop :=
  -(1 / 2 : K) < x - (n : K) ∧ x - (n : K) < 1 / 2

theorem half_unique {x : K} {m n : Nat} (hm : WithinHalf x m) (hn : WithinHalf x n) :
    m = n := by
  have half : (1 : K) / 2 * 2 = 1 := Field.div_mul_cancel (by grind)
  unfold WithinHalf at hm hn
  rcases Nat.lt_trichotomy m n with h | h | h
  · have hmn := OrderedRing.natCast_le_natCast_of_le (R := K) (m+1) n h
    rw [Semiring.natCast_succ] at hmn
    grind
  · exact h
  · have hnm := OrderedRing.natCast_le_natCast_of_le (R := K) (n+1) m h
    rw [Semiring.natCast_succ] at hnm
    grind

theorem recover_integer {x C L : K} {r : Nat}
    (h : 0 ≤ x - (r : K) ∧ x - (r : K) ≤ C / L) (pos : 0 < L) (large : 2*C < L) :
    WithinHalf x r ∧ ∀ n, WithinHalf x n → n = r := by
  have half : (1 : K) / 2 * 2 = 1 := Field.div_mul_cancel (by grind)
  have small : C / L < 1 / 2 := by
    rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ pos]
    have e : 1 / 2 * L * 2 = L := by
      calc
        _ = (1 / 2 * 2) * L := by grind
        _ = L := by rw [half, Semiring.one_mul]
    grind
  have hr : WithinHalf x r := by unfold WithinHalf; grind
  exact ⟨hr, fun _ hn => half_unique hn hr⟩

/-- The implicit constant and starting length may depend on the candidate. -/
def WaveEstimate (L : Lengths T K) (E : T → K) (r : Nat) : Prop :=
  ∃ C start : K, ∀ t, start ≤ L.value t →
    0 ≤ E t - (r : K) ∧ E t - (r : K) ≤ C / L.value t

theorem multiplicity_unique {L : Lengths T K} {E : T → K} {r n : Nat}
    (hr : WaveEstimate L E r) (hn : WaveEstimate L E n) : r = n := by
  obtain ⟨C, a, h⟩ := hr
  obtain ⟨D, b, g⟩ := hn
  obtain ⟨i, ha, hc⟩ := beyond L a (2*C)
  obtain ⟨j, hb, hd⟩ := beyond L b (2*D)
  obtain ⟨k, hi, hj⟩ := beyond L (L.value i) (L.value j)
  obtain ⟨t, hk, ht⟩ := beyond L (L.value k) 0
  exact half_unique (recover_integer (h t (by grind)) ht (by grind)).1
    (recover_integer (g t (by grind)) ht (by grind)).1

/-- At a noncentral frequency the two observations are distinct. Their phases
cancel from the quadratic form, leaving exactly the multiplicity. -/
theorem signed_pair {τ d : K} (hτ : τ ≠ 0) (hd : 0 < d) (r : Nat)
    (z : K → Complex K) (hz : z (-τ) = (z τ).conj) (amp : (z τ).normSq = d) :
    [τ, -τ].Nodup ∧ quadratic [τ, -τ] (fun _ => (r : K) / (2*d)) z = (r : K) := by
  have norm : (z (-τ)).normSq = d := by
    rw [hz, ← amp]
    unfold Complex.normSq Complex.conj
    grind
  constructor
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil]
    grind
  · simp only [quadratic, total, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, norm, amp]
    have cancel : (r : K) / (2*d) * (2*d) = (r : K) := Field.div_mul_cancel (by grind)
    grind

/-- §7 analytic inputs: Fourier observation, lower comparison on the signed
pair, upper comparison before normalization, and a bound on the ratio. -/
structure WaveData (K : Type) [Field K] [LE K] [LT K] where
  τ : K
  noncentral : τ ≠ 0
  d : K
  dim_pos : 0 < d
  r : Nat
  observation : K → K → Complex K
  energy : K → K → K
  denominator : K → K
  C₁ : K
  B : K
  reality : ∀ L, 1 ≤ L → observation L (-τ) = (observation L τ).conj
  amplitude : ∀ L, 1 ≤ L → (observation L τ).normSq = d
  lower : ∀ L, 1 ≤ L → ∀ s, 0 < s →
    quadratic [τ, -τ] (fun _ => (r : K) / (2*d)) (observation L) ≤ energy L s
  upper : ∀ L, 1 ≤ L → ∀ s, 0 < s →
    energy L s ≤ (r : K) * (L / denominator L)^2 + C₁ / L
  ratio : ∀ L, 1 ≤ L → (L / denominator L)^2 - 1 ≤ B / L

theorem wave_bound (W : WaveData K) (L : K) (hL : 1 ≤ L) (s : K) (hs : 0 < s) :
    0 ≤ W.energy L s - (W.r : K) ∧
    W.energy L s - (W.r : K) ≤ ((W.r : K)*W.B + W.C₁) / L := by
  constructor
  · have h := W.lower L hL s hs
    rw [(signed_pair W.noncentral W.dim_pos W.r (W.observation L)
      (W.reality L hL) (W.amplitude L hL)).2] at h
    grind
  · have h := W.upper L hL s hs
    have h' := OrderedRing.mul_le_mul_of_nonneg_left (W.ratio L hL)
      (OrderedRing.natCast_nonneg (a := W.r))
    rw [Field.mul_div] at h'
    have e : ((W.r : K)*W.B + W.C₁) / L = (W.r : K)*W.B / L + W.C₁ / L := by
      simp only [Field.div_eq_mul_inv]
      grind
    rw [e]
    grind

theorem varying_width (W : WaveData K) (L : Lengths T K) (s : T → K)
    (hs : ∀ t, 0 < s t) :
    WaveEstimate L (fun t => W.energy (L.value t) (s t)) W.r :=
  ⟨(W.r : K)*W.B + W.C₁, 1, fun t ht => wave_bound W _ ht _ (hs t)⟩

end Multiplicity
end SpectralSIT
