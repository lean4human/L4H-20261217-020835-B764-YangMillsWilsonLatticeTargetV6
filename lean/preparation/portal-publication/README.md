# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Yang–Mills existence and mass gap via the Wilson lattice (Target v6)

## Original statement

    For every closed subgroup $G$ of a finite-dimensional unitary matrix group with connected underlying space and nonabelian simple real Lie algebra, does there exist a four-dimensional quantum field theory satisfying all the conditions of YangMillsTarget v6? Its Wightman theory and Schwinger functions must satisfy A, B and C below and its joint energy–momentum projection $E$ must satisfy
    $$
    \exists m\in\mathbb R,\quad m>0\quad\text{and}\quad E\bigl(\{q:q\ne 0,\ q_0^2-\|\mathbf q\|^2<m^2\}\bigr)=0.
    $$
    Here $q_0$ is the energy and $\mathbf q$ is the spatial momentum. This condition excludes nonzero lightlike momentum and gives a positive threshold. The source specifies this projection condition without an explicit finite-supremum clause.
    
    This question concerns the exact Wilson-lattice Target v6 of javadnoorb and contributors. Jaffe and Witten's Clay problem has a separate scope. It asks for a finite spectral-gap supremum, the correspondence with gauge-invariant differential polynomials in the curvature, and the prescribed short-distance agreement, including an operator product expansion.

## Source or original work

    javadnoorb and contributors, YangMillsTarget v6, 2026. Statement.lean, MillenniumYangMills. Drafted with Claude Code under the maintainer’s direction.

## Definitions and assumptions

    **A. Relativistic quantum field theory.** Require Wightman W0–W3 on the same Hilbert space, with its translation action, joint spectral measure, unique vacuum, common invariant domain and faithful fields. At distinct points the Schwinger functions are multilinear in the labels, symmetric under simultaneous permutation and smooth. Their ordered imaginary-time continuation is holomorphic in the times, jointly continuous in times and spatial points, and polynomially bounded on compact sets of strictly ordered imaginary heights. On imaginary times it gives the Schwinger functions. The boundary integrals against product Schwartz tests are eventually integrable and tend to the vacuum expectations of the ordered products of the smeared fields.
    
    **B. Wilson lattice origin.** Choose a closed unitary presentation topologically isomorphic to $G$. Every continuous automorphism of the chosen group that preserves the matrix trace must be inner. Use normalized Haar measure and the Wilson plaquette action on periodic four-dimensional tori. The spacings are reciprocals of strictly increasing positive integer denominators with bounded consecutive ratios. The coupling has a volume limit uniform in the spacing index and follows the specified two-loop trajectory, with bounded error uniform in volume. Writing $L=\log(1/a)$ for spacing $a$, the trajectory is $sL+(51/121)s\log L$, with $s=11 C_A/(24\pi^2)$ and the adjoint Casimir computed in the normalized trace form of the chosen presentation. Spanning fields are realized by fixed-stencil polynomials in traces of closed Wilson loops with coefficients allowed to depend on spacing and volume. All required smeared limits use one common order, either the full mesh limit at each suitable torus followed by the full volume limit, or the full volume limit at each spacing followed by the full mesh limit. For each loop polynomial whose own correlations and reflection pairing converge in that order with spacing-only coefficients, there must be a field and coefficients, now allowed to depend on volume, preserving the own-correlation limits and giving the required joint limits with the spanning fields. The reflection pairing uses the time-reflected, reversed loops and conjugated coefficients.
    
    **C. Ward identities, short distances and interaction.** Require a symmetric stress tensor with the source's translation and rotation Ward identities, including the boost case, and a Hermitian scalar trace $\Theta$. For the connected correlations at time-axis separation $r\to0^+$ and $L_r=\log(1/r)$, the trace law has amplitude $3\dim G/\pi^4$ under multiplication by $r^8L_r^2$ and relative next term $-(102/121)\log L_r/L_r$. The full tensor two-point function multiplied by $r^8$ tends to $(4\dim G/\pi^4)$ times the time-axis spin-two structure of the source. Exclude a simultaneous representation of all distinct-point Schwinger functions by Wick polynomials in finitely many generalized free fields in the precise pairing sense of the source.
    
    **Source license and notices**
    
    ```text
                                     Apache License
                               Version 2.0, January 2004
                            http://www.apache.org/licenses/
    
       TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION
    
       1. Definitions.
    
          "License" shall mean the terms and conditions for use, reproduction,
          and distribution as defined by Sections 1 through 9 of this document.
    
          "Licensor" shall mean the copyright owner or entity authorized by
          the copyright owner that is granting the License.
    
          "Legal Entity" shall mean the union of the acting entity and all
          other entities that control, are controlled by, or are under common
          control with that entity. For the purposes of this definition,
          "control" means (i) the power, direct or indirect, to cause the
          direction or management of such entity, whether by contract or
          otherwise, or (ii) ownership of fifty percent (50%) or more of the
          outstanding shares, or (iii) beneficial ownership of such entity.
    
          "You" (or "Your") shall mean an individual or Legal Entity
          exercising permissions granted by this License.
    
          "Source" form shall mean the preferred form for making modifications,
          including but not limited to software source code, documentation
          source, and configuration files.
    
          "Object" form shall mean any form resulting from mechanical
          transformation or translation of a Source form, including but
          not limited to compiled object code, generated documentation,
          and conversions to other media types.
    
          "Work" shall mean the work of authorship, whether in Source or
          Object form, made available under the License, as indicated by a
          copyright notice that is included in or attached to the work
          (an example is provided in the Appendix below).
    
          "Derivative Works" shall mean any work, whether in Source or Object
          form, that is based on (or derived from) the Work and for which the
          editorial revisions, annotations, elaborations, or other modifications
          represent, as a whole, an original work of authorship. For the purposes
          of this License, Derivative Works shall not include works that remain
          separable from, or merely link (or bind by name) to the interfaces of,
          the Work and Derivative Works thereof.
    
          "Contribution" shall mean any work of authorship, including
          the original version of the Work and any modifications or additions
          to that Work or Derivative Works thereof, that is intentionally
          submitted to Licensor for inclusion in the Work by the copyright owner
          or by an individual or Legal Entity authorized to submit on behalf of
          the copyright owner. For the purposes of this definition, "submitted"
          means any form of electronic, verbal, or written communication sent
          to the Licensor or its representatives, including but not limited to
          communication on electronic mailing lists, source code control systems,
          and issue tracking systems that are managed by, or on behalf of, the
          Licensor for the purpose of discussing and improving the Work, but
          excluding communication that is conspicuously marked or otherwise
          designated in writing by the copyright owner as "Not a Contribution."
    
          "Contributor" shall mean Licensor and any individual or Legal Entity
          on behalf of whom a Contribution has been received by Licensor and
          subsequently incorporated within the Work.
    
       2. Grant of Copyright License. Subject to the terms and conditions of
          this License, each Contributor hereby grants to You a perpetual,
          worldwide, non-exclusive, no-charge, royalty-free, irrevocable
          copyright license to reproduce, prepare Derivative Works of,
          publicly display, publicly perform, sublicense, and distribute the
          Work and such Derivative Works in Source or Object form.
    
       3. Grant of Patent License. Subject to the terms and conditions of
          this License, each Contributor hereby grants to You a perpetual,
          worldwide, non-exclusive, no-charge, royalty-free, irrevocable
          (except as stated in this section) patent license to make, have made,
          use, offer to sell, sell, import, and otherwise transfer the Work,
          where such license applies only to those patent claims licensable
          by such Contributor that are necessarily infringed by their
          Contribution(s) alone or by combination of their Contribution(s)
          with the Work to which such Contribution(s) was submitted. If You
          institute patent litigation against any entity (including a
          cross-claim or counterclaim in a lawsuit) alleging that the Work
          or a Contribution incorporated within the Work constitutes direct
          or contributory patent infringement, then any patent licenses
          granted to You under this License for that Work shall terminate
          as of the date such litigation is filed.
    
       4. Redistribution. You may reproduce and distribute copies of the
          Work or Derivative Works thereof in any medium, with or without
          modifications, and in Source or Object form, provided that You
          meet the following conditions:
    
          (a) You must give any other recipients of the Work or
              Derivative Works a copy of this License; and
    
          (b) You must cause any modified files to carry prominent notices
              stating that You changed the files; and
    
          (c) You must retain, in the Source form of any Derivative Works
              that You distribute, all copyright, patent, trademark, and
              attribution notices from the Source form of the Work,
              excluding those notices that do not pertain to any part of
              the Derivative Works; and
    
          (d) If the Work includes a "NOTICE" text file as part of its
              distribution, then any Derivative Works that You distribute must
              include a readable copy of the attribution notices contained
              within such NOTICE file, excluding those notices that do not
              pertain to any part of the Derivative Works, in at least one
              of the following places: within a NOTICE text file distributed
              as part of the Derivative Works; within the Source form or
              documentation, if provided along with the Derivative Works; or,
              within a display generated by the Derivative Works, if and
              wherever such third-party notices normally appear. The contents
              of the NOTICE file are for informational purposes only and
              do not modify the License. You may add Your own attribution
              notices within Derivative Works that You distribute, alongside
              or as an addendum to the NOTICE text from the Work, provided
              that such additional attribution notices cannot be construed
              as modifying the License.
    
          You may add Your own copyright statement to Your modifications and
          may provide additional or different license terms and conditions
          for use, reproduction, or distribution of Your modifications, or
          for any such Derivative Works as a whole, provided Your use,
          reproduction, and distribution of the Work otherwise complies with
          the conditions stated in this License.
    
       5. Submission of Contributions. Unless You explicitly state otherwise,
          any Contribution intentionally submitted for inclusion in the Work
          by You to the Licensor shall be under the terms and conditions of
          this License, without any additional terms or conditions.
          Notwithstanding the above, nothing herein shall supersede or modify
          the terms of any separate license agreement you may have executed
          with Licensor regarding such Contributions.
    
       6. Trademarks. This License does not grant permission to use the trade
          names, trademarks, service marks, or product names of the Licensor,
          except as required for reasonable and customary use in describing the
          origin of the Work and reproducing the content of the NOTICE file.
    
       7. Disclaimer of Warranty. Unless required by applicable law or
          agreed to in writing, Licensor provides the Work (and each
          Contributor provides its Contributions) on an "AS IS" BASIS,
          WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
          implied, including, without limitation, any warranties or conditions
          of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
          PARTICULAR PURPOSE. You are solely responsible for determining the
          appropriateness of using or redistributing the Work and assume any
          risks associated with Your exercise of permissions under this License.
    
       8. Limitation of Liability. In no event and under no legal theory,
          whether in tort (including negligence), contract, or otherwise,
          unless required by applicable law (such as deliberate and grossly
          negligent acts) or agreed to in writing, shall any Contributor be
          liable to You for damages, including any direct, indirect, special,
          incidental, or consequential damages of any character arising as a
          result of this License or out of the use or inability to use the
          Work (including but not limited to damages for loss of goodwill,
          work stoppage, computer failure or malfunction, or any and all
          other commercial damages or losses), even if such Contributor
          has been advised of the possibility of such damages.
    
       9. Accepting Warranty or Additional Liability. While redistributing
          the Work or Derivative Works thereof, You may choose to offer,
          and charge a fee for, acceptance of support, warranty, indemnity,
          or other liability obligations and/or rights consistent with this
          License. However, in accepting such obligations, You may act only
          on Your own behalf and on Your sole responsibility, not on behalf
          of any other Contributor, and only if You agree to indemnify,
          defend, and hold each Contributor harmless for any liability
          incurred by, or claims asserted against, such Contributor by reason
          of your accepting any such warranty or additional liability.
    
       END OF TERMS AND CONDITIONS
    
       APPENDIX: How to apply the Apache License to your work.
    
          To apply the Apache License to your work, attach the following
          boilerplate notice, with the fields enclosed by brackets "[]"
          replaced with your own identifying information. (Don't include
          the brackets!)  The text should be enclosed in the appropriate
          comment syntax for the file format. We also recommend that a
          file or class name and description of purpose be included on the
          same "printed page" as the copyright notice for easier
          identification within third-party archives.
    
       Copyright [yyyy] [name of copyright owner]
    
       Licensed under the Apache License, Version 2.0 (the "License");
       you may not use this file except in compliance with the License.
       You may obtain a copy of the License at
    
           http://www.apache.org/licenses/LICENSE-2.0
    
       Unless required by applicable law or agreed to in writing, software
       distributed under the License is distributed on an "AS IS" BASIS,
       WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
       See the License for the specific language governing permissions and
       limitations under the License.
    
    YangMillsTarget
    Copyright 2026 javadnoorb and contributors.
    Licensed under the Apache License, Version 2.0 (see LICENSE).
    
    The statement, Lean code, controls, review notes and documentation in this repository were drafted by AI agents
    (Claude Code, running Anthropic's Claude models) under the maintainer's direction. See TRANSPARENCY.md and
    CREDITS.md.
    
    -------------------------------------------------------------------------------
    Third-party files included
    -------------------------------------------------------------------------------
    
    The following files come from the repository https://github.com/yang-mills-group/OpenAI-YM-20261028 at commit
    3456e5e75cf8d4cd558955a5c7638fba2d68f464 ("Import original October 28 OpenAI Yang-Mills submission"), released
    under the Apache License, Version 2.0:
    
      YangMillsTarget/Wightman.lean      = its PublicTheory.lean, unchanged
      YangMillsTarget/WilsonLattice.lean = its PublicWilson.lean, MODIFIED: on 2026-11-27 definitions were added
                                           after its original text (WilsonFamily.ConvergesVolumeFirst, LimitOrder,
                                           WilsonFamily.ConvergesIn); the original lines are unchanged
    
    In each, one comment line was added at the top (naming the source file) and the import lines were changed to the
    module names of this package.
    
      YangMillsTarget/Continuation.lean  = MODIFIED excerpt of its ChallengeSpec.lean: ten definitions copied with
                                           their bodies unchanged (Hierarchy.timePair, OPEPoint, OPEPoints,
                                           OPEComplexTimes, OPESpacePoints, orderedTube, complexShift, imaginaryTimes,
                                           spatialPoints, tensorTest), renamed on 2026-11-28 (timeAxisPair,
                                           Continuation.EuclideanPoint, ...), with a new header comment
      Lattice/ChallengeSpec.lean         = its ChallengeSpec.lean, unchanged except the import line (its
                                           `import PublicWilson` became `import YangMillsTarget.WilsonLattice`);
                                           imported by the strong-coupling lattice package (added 2026-12-10); one
                                           comment line was added at the top (naming the source file)
    
    The NOTICE file of that repository states, for these files:
    
      "Wilson Yang–Mills source distribution
      Project license: Apache License, Version 2.0 (see LICENSE).
    
      The public gauge, Wightman and OPE interfaces and portions of the proof adapters
      in PublicTheory.lean, ChallengeSpec.lean, PublicView.lean, WilsonBridge.lean and
      HierarchyBridge.lean adapt earlier challenge and solution sources at revision
      eea94292e31734d46498be7836d7e8fa50ca8cd2. Changes include the explicit
      Wilson limit, geometric Poincaré action, shared spectator hierarchy and the
      projection of the detailed construction."
    
    -------------------------------------------------------------------------------
    Build dependencies (fetched by Lake, not redistributed)
    -------------------------------------------------------------------------------
    
    Lean 4 and Lake (Apache-2.0), Mathlib (Apache-2.0) and its dependencies (batteries, aesop, Qq, ProofWidgets4,
    plausible, LeanSearchClient, import-graph: Apache-2.0; lean4-cli: MIT). Their licenses apply to them.
    ```
