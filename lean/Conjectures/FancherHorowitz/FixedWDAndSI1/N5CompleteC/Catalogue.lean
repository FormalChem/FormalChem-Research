import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Census

/-! Lexicographic cover in decreasing order of the omitted arc bits.
The list of representatives is extracted from the checked tree. -/

namespace FancherHorowitz.FixedWDAndSI1.N5
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def edges0 : List Edge := [(4,0),(3,4),(2,3),(1,2),(0,1)]

def edges1 : List Edge := [(4,0),(3,4),(2,3),(1,0),(0,2),(0,1)]

def edges2 : List Edge := [(4,1),(3,4),(2,3),(1,0),(0,2),(0,1)]

def edges3 : List Edge := [(4,0),(3,4),(2,3),(1,2),(0,2),(0,1)]

def edges4 : List Edge := [(4,0),(3,4),(2,3),(1,3),(0,2),(0,1)]

def edges5 : List Edge := [(4,0),(3,0),(2,4),(1,3),(0,2),(0,1)]

def edges6 : List Edge := [(4,1),(3,0),(2,4),(1,3),(0,2),(0,1)]

def edges7 : List Edge := [(4,3),(3,0),(2,4),(1,3),(0,2),(0,1)]

def edges8 : List Edge := [(4,0),(3,4),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges9 : List Edge := [(4,1),(3,4),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges10 : List Edge := [(4,0),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges11 : List Edge := [(4,1),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges12 : List Edge := [(4,2),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges13 : List Edge := [(4,0),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges14 : List Edge := [(4,1),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges15 : List Edge := [(4,0),(3,4),(2,4),(1,0),(0,3),(0,2),(0,1)]

def edges16 : List Edge := [(4,1),(3,4),(2,4),(1,0),(0,3),(0,2),(0,1)]

def edges17 : List Edge := [(4,0),(3,4),(2,3),(1,2),(0,3),(0,2),(0,1)]

def edges18 : List Edge := [(4,0),(3,2),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges19 : List Edge := [(4,0),(3,4),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges20 : List Edge := [(4,0),(3,4),(2,4),(1,4),(0,3),(0,2),(0,1)]

def edges21 : List Edge := [(4,0),(3,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges22 : List Edge := [(4,0),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges23 : List Edge := [(4,1),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges24 : List Edge := [(4,2),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges25 : List Edge := [(4,0),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges26 : List Edge := [(4,1),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges27 : List Edge := [(4,2),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges28 : List Edge := [(4,0),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges29 : List Edge := [(4,1),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges30 : List Edge := [(4,0),(3,4),(2,4),(1,3),(1,0),(0,2),(0,1)]

def edges31 : List Edge := [(4,0),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges32 : List Edge := [(4,1),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges33 : List Edge := [(4,2),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges34 : List Edge := [(4,0),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges35 : List Edge := [(4,1),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges36 : List Edge := [(4,2),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges37 : List Edge := [(4,3),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges38 : List Edge := [(4,1),(3,1),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges39 : List Edge := [(4,2),(3,1),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges40 : List Edge := [(4,3),(3,1),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges41 : List Edge := [(4,0),(3,4),(3,0),(2,3),(1,0),(0,2),(0,1)]

def edges42 : List Edge := [(4,1),(3,4),(3,0),(2,3),(1,0),(0,2),(0,1)]

def edges43 : List Edge := [(4,2),(3,4),(3,0),(2,3),(1,0),(0,2),(0,1)]

def edges44 : List Edge := [(4,0),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges45 : List Edge := [(4,1),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges46 : List Edge := [(4,2),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges47 : List Edge := [(4,3),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges48 : List Edge := [(4,1),(3,4),(3,2),(2,3),(1,0),(0,2),(0,1)]

def edges49 : List Edge := [(4,1),(4,0),(3,4),(2,3),(1,0),(0,2),(0,1)]

def edges50 : List Edge := [(4,2),(4,0),(3,4),(2,3),(1,0),(0,2),(0,1)]

def edges51 : List Edge := [(4,2),(4,1),(3,4),(2,3),(1,0),(0,2),(0,1)]

def edges52 : List Edge := [(4,0),(3,4),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges53 : List Edge := [(4,0),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges54 : List Edge := [(4,1),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges55 : List Edge := [(4,3),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges56 : List Edge := [(4,0),(3,2),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges57 : List Edge := [(4,0),(3,4),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges58 : List Edge := [(4,0),(3,0),(2,4),(2,3),(1,2),(0,2),(0,1)]

def edges59 : List Edge := [(4,1),(3,0),(2,4),(2,3),(1,2),(0,2),(0,1)]

def edges60 : List Edge := [(4,3),(3,0),(2,4),(2,3),(1,2),(0,2),(0,1)]

def edges61 : List Edge := [(4,1),(3,4),(3,0),(2,3),(1,2),(0,2),(0,1)]

def edges62 : List Edge := [(4,2),(3,4),(3,0),(2,3),(1,2),(0,2),(0,1)]

def edges63 : List Edge := [(4,0),(3,4),(3,1),(2,3),(1,2),(0,2),(0,1)]

def edges64 : List Edge := [(4,0),(3,0),(2,3),(1,4),(1,3),(0,2),(0,1)]

def edges65 : List Edge := [(4,2),(3,0),(2,3),(1,4),(1,3),(0,2),(0,1)]

def edges66 : List Edge := [(4,0),(3,0),(2,0),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges67 : List Edge := [(4,1),(3,0),(2,0),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges68 : List Edge := [(4,1),(3,1),(2,0),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges69 : List Edge := [(4,2),(3,1),(2,0),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges70 : List Edge := [(4,3),(3,1),(2,0),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges71 : List Edge := [(4,1),(3,1),(2,1),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges72 : List Edge := [(4,2),(3,1),(2,1),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges73 : List Edge := [(4,2),(3,2),(2,1),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges74 : List Edge := [(4,3),(3,2),(2,1),(1,0),(0,4),(0,3),(0,2),(0,1)]

def edges75 : List Edge := [(4,0),(3,4),(2,0),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges76 : List Edge := [(4,1),(3,4),(2,0),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges77 : List Edge := [(4,2),(3,4),(2,0),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges78 : List Edge := [(4,0),(3,4),(2,1),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges79 : List Edge := [(4,1),(3,4),(2,1),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges80 : List Edge := [(4,2),(3,4),(2,1),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges81 : List Edge := [(4,0),(3,4),(2,3),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges82 : List Edge := [(4,1),(3,4),(2,3),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges83 : List Edge := [(4,0),(3,0),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges84 : List Edge := [(4,1),(3,0),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges85 : List Edge := [(4,3),(3,0),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges86 : List Edge := [(4,0),(3,1),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges87 : List Edge := [(4,1),(3,1),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges88 : List Edge := [(4,3),(3,1),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges89 : List Edge := [(4,0),(3,2),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges90 : List Edge := [(4,1),(3,2),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges91 : List Edge := [(4,0),(3,4),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges92 : List Edge := [(4,1),(3,4),(2,4),(1,2),(1,0),(0,3),(0,2),(0,1)]

def edges93 : List Edge := [(4,0),(3,0),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges94 : List Edge := [(4,1),(3,0),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges95 : List Edge := [(4,2),(3,0),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges96 : List Edge := [(4,0),(3,1),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges97 : List Edge := [(4,1),(3,1),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges98 : List Edge := [(4,2),(3,1),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges99 : List Edge := [(4,3),(3,1),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges100 : List Edge := [(4,0),(3,2),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges101 : List Edge := [(4,1),(3,2),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges102 : List Edge := [(4,2),(3,2),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges103 : List Edge := [(4,3),(3,2),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges104 : List Edge := [(4,0),(3,4),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges105 : List Edge := [(4,1),(3,4),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges106 : List Edge := [(4,2),(3,4),(2,0),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges107 : List Edge := [(4,0),(3,1),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges108 : List Edge := [(4,1),(3,1),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges109 : List Edge := [(4,2),(3,1),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges110 : List Edge := [(4,0),(3,2),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges111 : List Edge := [(4,1),(3,2),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges112 : List Edge := [(4,2),(3,2),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges113 : List Edge := [(4,3),(3,2),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges114 : List Edge := [(4,0),(3,4),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges115 : List Edge := [(4,1),(3,4),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges116 : List Edge := [(4,2),(3,4),(2,1),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges117 : List Edge := [(4,0),(3,4),(2,3),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges118 : List Edge := [(4,1),(3,4),(2,3),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges119 : List Edge := [(4,0),(3,4),(2,4),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges120 : List Edge := [(4,1),(3,4),(2,4),(1,4),(1,0),(0,3),(0,2),(0,1)]

def edges121 : List Edge := [(4,0),(3,4),(3,1),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges122 : List Edge := [(4,1),(3,4),(3,1),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges123 : List Edge := [(4,2),(3,4),(3,1),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges124 : List Edge := [(4,3),(3,4),(3,1),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges125 : List Edge := [(4,1),(4,0),(3,4),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges126 : List Edge := [(4,3),(4,0),(3,4),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges127 : List Edge := [(4,2),(4,1),(3,4),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges128 : List Edge := [(4,3),(4,1),(3,4),(2,0),(1,0),(0,3),(0,2),(0,1)]

def edges129 : List Edge := [(4,0),(3,4),(2,3),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges130 : List Edge := [(4,1),(3,4),(2,3),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges131 : List Edge := [(4,2),(3,4),(2,3),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges132 : List Edge := [(4,0),(3,1),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges133 : List Edge := [(4,1),(3,1),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges134 : List Edge := [(4,2),(3,1),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges135 : List Edge := [(4,3),(3,1),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges136 : List Edge := [(4,0),(3,2),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges137 : List Edge := [(4,1),(3,2),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges138 : List Edge := [(4,2),(3,2),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges139 : List Edge := [(4,3),(3,2),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges140 : List Edge := [(4,0),(3,4),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges141 : List Edge := [(4,1),(3,4),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges142 : List Edge := [(4,2),(3,4),(2,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges143 : List Edge := [(4,0),(3,4),(3,2),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges144 : List Edge := [(4,1),(3,4),(3,2),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges145 : List Edge := [(4,2),(3,4),(3,2),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges146 : List Edge := [(4,3),(3,4),(3,2),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges147 : List Edge := [(4,1),(4,0),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges148 : List Edge := [(4,2),(4,0),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges149 : List Edge := [(4,3),(4,0),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges150 : List Edge := [(4,2),(4,1),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges151 : List Edge := [(4,3),(4,1),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges152 : List Edge := [(4,3),(4,2),(3,4),(2,1),(1,0),(0,3),(0,2),(0,1)]

def edges153 : List Edge := [(4,0),(3,2),(2,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges154 : List Edge := [(4,1),(3,2),(2,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges155 : List Edge := [(4,0),(3,4),(2,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges156 : List Edge := [(4,1),(3,4),(2,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges157 : List Edge := [(4,1),(4,0),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges158 : List Edge := [(4,2),(4,0),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges159 : List Edge := [(4,3),(4,0),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges160 : List Edge := [(4,2),(4,1),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges161 : List Edge := [(4,3),(4,1),(3,4),(2,3),(1,0),(0,3),(0,2),(0,1)]

def edges162 : List Edge := [(4,1),(4,0),(3,4),(2,4),(1,0),(0,3),(0,2),(0,1)]

def edges163 : List Edge := [(4,2),(4,0),(3,4),(2,4),(1,0),(0,3),(0,2),(0,1)]

def edges164 : List Edge := [(4,2),(4,1),(3,4),(2,4),(1,0),(0,3),(0,2),(0,1)]

def edges165 : List Edge := [(4,0),(3,4),(2,1),(1,3),(1,2),(0,3),(0,2),(0,1)]

def edges166 : List Edge := [(4,0),(3,4),(2,3),(1,3),(1,2),(0,3),(0,2),(0,1)]

def edges167 : List Edge := [(4,0),(3,4),(2,4),(1,3),(1,2),(0,3),(0,2),(0,1)]

def edges168 : List Edge := [(4,0),(3,1),(2,1),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges169 : List Edge := [(4,0),(3,2),(2,1),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges170 : List Edge := [(4,0),(3,4),(2,1),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges171 : List Edge := [(4,0),(3,1),(2,3),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges172 : List Edge := [(4,0),(3,4),(2,3),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges173 : List Edge := [(4,0),(3,1),(2,4),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges174 : List Edge := [(4,0),(3,2),(2,4),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges175 : List Edge := [(4,0),(3,4),(2,4),(1,4),(1,2),(0,3),(0,2),(0,1)]

def edges176 : List Edge := [(4,1),(4,0),(3,4),(2,3),(1,2),(0,3),(0,2),(0,1)]

def edges177 : List Edge := [(4,2),(4,0),(3,4),(2,3),(1,2),(0,3),(0,2),(0,1)]

def edges178 : List Edge := [(4,3),(4,0),(3,4),(2,3),(1,2),(0,3),(0,2),(0,1)]

def edges179 : List Edge := [(4,1),(4,0),(3,2),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges180 : List Edge := [(4,2),(4,0),(3,2),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges181 : List Edge := [(4,1),(4,0),(3,4),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges182 : List Edge := [(4,2),(4,0),(3,4),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges183 : List Edge := [(4,3),(4,0),(3,4),(2,4),(1,2),(0,3),(0,2),(0,1)]

def edges184 : List Edge := [(4,1),(4,0),(3,4),(2,4),(1,4),(0,3),(0,2),(0,1)]

def edges185 : List Edge := [(4,0),(3,4),(2,3),(2,0),(1,2),(1,0),(0,2),(0,1)]

def edges186 : List Edge := [(4,1),(3,4),(2,3),(2,0),(1,2),(1,0),(0,2),(0,1)]

def edges187 : List Edge := [(4,2),(3,4),(2,3),(2,0),(1,2),(1,0),(0,2),(0,1)]

def edges188 : List Edge := [(4,0),(3,0),(2,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges189 : List Edge := [(4,1),(3,0),(2,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges190 : List Edge := [(4,2),(3,0),(2,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges191 : List Edge := [(4,3),(3,0),(2,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges192 : List Edge := [(4,0),(3,4),(3,0),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges193 : List Edge := [(4,1),(3,4),(3,0),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges194 : List Edge := [(4,2),(3,4),(3,0),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges195 : List Edge := [(4,3),(3,4),(3,0),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges196 : List Edge := [(4,0),(3,4),(3,2),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges197 : List Edge := [(4,1),(4,0),(3,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges198 : List Edge := [(4,2),(4,0),(3,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges199 : List Edge := [(4,3),(4,0),(3,4),(2,3),(1,2),(1,0),(0,2),(0,1)]

def edges200 : List Edge := [(4,0),(3,4),(2,3),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges201 : List Edge := [(4,1),(3,4),(2,3),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges202 : List Edge := [(4,0),(3,0),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges203 : List Edge := [(4,1),(3,0),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges204 : List Edge := [(4,2),(3,0),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges205 : List Edge := [(4,3),(3,0),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges206 : List Edge := [(4,1),(3,1),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges207 : List Edge := [(4,2),(3,1),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges208 : List Edge := [(4,3),(3,1),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges209 : List Edge := [(4,1),(3,2),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges210 : List Edge := [(4,3),(3,2),(2,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges211 : List Edge := [(4,0),(3,4),(3,0),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges212 : List Edge := [(4,1),(3,4),(3,0),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges213 : List Edge := [(4,2),(3,4),(3,0),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges214 : List Edge := [(4,3),(3,4),(3,0),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges215 : List Edge := [(4,0),(3,4),(3,2),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges216 : List Edge := [(4,1),(3,4),(3,2),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges217 : List Edge := [(4,2),(3,4),(3,2),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges218 : List Edge := [(4,3),(3,4),(3,2),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges219 : List Edge := [(4,1),(4,0),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges220 : List Edge := [(4,2),(4,0),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges221 : List Edge := [(4,3),(4,0),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges222 : List Edge := [(4,2),(4,1),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges223 : List Edge := [(4,3),(4,1),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges224 : List Edge := [(4,3),(4,2),(3,4),(2,0),(1,3),(1,0),(0,2),(0,1)]

def edges225 : List Edge := [(4,0),(3,4),(2,3),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges226 : List Edge := [(4,1),(3,4),(2,3),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges227 : List Edge := [(4,2),(3,4),(2,3),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges228 : List Edge := [(4,0),(3,0),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges229 : List Edge := [(4,1),(3,0),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges230 : List Edge := [(4,2),(3,0),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges231 : List Edge := [(4,3),(3,0),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges232 : List Edge := [(4,0),(3,2),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges233 : List Edge := [(4,1),(3,2),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges234 : List Edge := [(4,2),(3,2),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges235 : List Edge := [(4,3),(3,2),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges236 : List Edge := [(4,0),(3,4),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges237 : List Edge := [(4,1),(3,4),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges238 : List Edge := [(4,2),(3,4),(2,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges239 : List Edge := [(4,0),(3,4),(3,2),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges240 : List Edge := [(4,1),(3,4),(3,2),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges241 : List Edge := [(4,2),(3,4),(3,2),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges242 : List Edge := [(4,3),(3,4),(3,2),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges243 : List Edge := [(4,1),(4,0),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges244 : List Edge := [(4,2),(4,0),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges245 : List Edge := [(4,3),(4,0),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges246 : List Edge := [(4,2),(4,1),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges247 : List Edge := [(4,3),(4,1),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges248 : List Edge := [(4,3),(4,2),(3,4),(2,1),(1,3),(1,0),(0,2),(0,1)]

def edges249 : List Edge := [(4,0),(3,2),(2,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges250 : List Edge := [(4,1),(3,2),(2,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges251 : List Edge := [(4,0),(3,4),(2,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges252 : List Edge := [(4,1),(3,4),(2,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges253 : List Edge := [(4,1),(4,0),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges254 : List Edge := [(4,2),(4,0),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges255 : List Edge := [(4,3),(4,0),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges256 : List Edge := [(4,2),(4,1),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges257 : List Edge := [(4,3),(4,1),(3,4),(2,3),(1,3),(1,0),(0,2),(0,1)]

def edges258 : List Edge := [(4,1),(4,0),(3,4),(2,4),(1,3),(1,0),(0,2),(0,1)]

def edges259 : List Edge := [(4,2),(4,0),(3,4),(2,4),(1,3),(1,0),(0,2),(0,1)]

def edges260 : List Edge := [(4,3),(4,0),(3,4),(2,4),(1,3),(1,0),(0,2),(0,1)]

def edges261 : List Edge := [(4,0),(3,4),(3,0),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges262 : List Edge := [(4,1),(3,4),(3,0),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges263 : List Edge := [(4,2),(3,4),(3,0),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges264 : List Edge := [(4,3),(3,4),(3,0),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges265 : List Edge := [(4,0),(3,4),(3,1),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges266 : List Edge := [(4,1),(3,4),(3,1),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges267 : List Edge := [(4,2),(3,4),(3,1),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges268 : List Edge := [(4,3),(3,4),(3,1),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges269 : List Edge := [(4,1),(4,0),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges270 : List Edge := [(4,2),(4,0),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges271 : List Edge := [(4,3),(4,0),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges272 : List Edge := [(4,2),(4,1),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges273 : List Edge := [(4,3),(4,1),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges274 : List Edge := [(4,3),(4,2),(3,4),(2,3),(2,1),(1,0),(0,2),(0,1)]

def edges275 : List Edge := [(4,0),(3,1),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges276 : List Edge := [(4,1),(3,1),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges277 : List Edge := [(4,2),(3,1),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges278 : List Edge := [(4,3),(3,1),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges279 : List Edge := [(4,0),(3,4),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges280 : List Edge := [(4,1),(3,4),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges281 : List Edge := [(4,3),(4,1),(3,0),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges282 : List Edge := [(4,1),(3,4),(3,1),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges283 : List Edge := [(4,3),(3,4),(3,1),(2,4),(2,3),(1,0),(0,2),(0,1)]

def edges284 : List Edge := [(4,1),(4,0),(3,4),(3,0),(2,3),(1,0),(0,2),(0,1)]

def edges285 : List Edge := [(4,2),(4,0),(3,4),(3,0),(2,3),(1,0),(0,2),(0,1)]

def edges286 : List Edge := [(4,2),(4,1),(3,4),(3,0),(2,3),(1,0),(0,2),(0,1)]

def edges287 : List Edge := [(4,1),(4,0),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges288 : List Edge := [(4,2),(4,0),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges289 : List Edge := [(4,2),(4,1),(3,4),(3,1),(2,3),(1,0),(0,2),(0,1)]

def edges290 : List Edge := [(4,0),(3,0),(2,4),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges291 : List Edge := [(4,1),(3,0),(2,4),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges292 : List Edge := [(4,3),(3,0),(2,4),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges293 : List Edge := [(4,0),(3,4),(2,4),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges294 : List Edge := [(4,0),(3,4),(3,0),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges295 : List Edge := [(4,1),(3,4),(3,0),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges296 : List Edge := [(4,2),(3,4),(3,0),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges297 : List Edge := [(4,2),(4,0),(3,4),(2,3),(1,3),(1,2),(0,2),(0,1)]

def edges298 : List Edge := [(4,0),(3,2),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges299 : List Edge := [(4,0),(3,4),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges300 : List Edge := [(4,1),(3,4),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges301 : List Edge := [(4,3),(4,0),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges302 : List Edge := [(4,3),(4,1),(3,0),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges303 : List Edge := [(4,3),(4,0),(3,2),(2,4),(1,3),(1,2),(0,2),(0,1)]

def edges304 : List Edge := [(4,2),(4,1),(3,4),(3,0),(2,3),(1,2),(0,2),(0,1)]

def edges305 : List Edge := [(4,0),(3,0),(2,4),(2,3),(1,4),(1,3),(0,2),(0,1)]

def census : Cover :=
  (.branch (.branch (.branch (.branch (.cut 0 1 [0]) (.larger 2430 2430)) (.larger 2830 2830))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2430 2430)) (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 742 1398)) (.larger 1398 742))
    (.larger 2154 586))
    (.branch (.branch (.branch (.keep edges0) (.larger 586 2154))
    (.larger 586 2154))
    (.larger 586 2154))))
    (.larger 2642 2642))
    (.larger 2778 2586))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2586 2778)) (.larger 2642 2642))
    (.larger 2778 2586))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2586 2778)) (.larger 586 2154))
    (.larger 586 2154)))
    (.larger 2586 2778))
    (.larger 2586 2778))
    (.larger 2586 2778)))
    (.larger 2642 2642)))
    (.larger 2902 2886))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2886 2902))
    (.larger 2902 2886))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2386 2402))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2402 2386)) (.larger 2386 2402)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2586 2778))
    (.larger 2886 2902))
    (.larger 2586 2778)))
    (.larger 2430 2430))
    (.larger 2886 2902))
    (.larger 2886 2902)))
    (.larger 2430 2430))
    (.larger 2902 2886)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2230 1830)) (.branch (.cut 0 2 [0, 1]) (.larger 1830 2230)))
    (.larger 1830 2230))
    (.larger 1830 2230)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2830 2830)) (.larger 2642 2642))
    (.larger 1830 2230))
    (.larger 1830 2230))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2642 2642)))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.cut 0 2 [0, 1])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.cut 0 2 [0, 1])) (.branch (.cut 0 2 [0, 1]) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2542 2638)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2826 2826)) (.branch (.cut 0 2 [0, 1]) (.larger 542 2014)))
    (.larger 2826 2826))
    (.larger 2430 2430))
    (.larger 2826 2826))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2830 2830)) (.branch (.cut 0 2 [0, 1]) (.larger 542 2014)))
    (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2830 2830)) (.larger 1826 2226)))
    (.branch (.branch (.branch (.cut 0 2 [0, 1]) (.larger 2430 2430)) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2430 2430))
    (.larger 2886 2902))
    (.larger 2886 2902)))
    (.larger 2430 2430))
    (.larger 2830 2830))
    (.larger 2926 2926)))
    (.larger 2430 2430))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 3, 4]) (.cut 1 0 [1, 3, 4])) (.larger 2410 2410))
    (.larger 2410 2410))
    (.larger 2410 2410)))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.larger 2410 2410))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 2410 2410)) (.larger 2410 2410)))
    (.larger 2410 2410))
    (.larger 1298 738)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 3]) (.cut 1 0 [1, 3])) (.branch (.cut 1 0 [1, 3]) (.larger 2410 2410)))
    (.branch (.branch (.cut 1 0 [1, 3]) (.larger 358 1334)) (.larger 2410 2410)))
    (.larger 2410 2410))
    (.larger 1358 1358))
    (.larger 2558 2558)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.keep edges7))
    (.branch (.cut 2 0 [2, 4]) (.larger 298 714)))
    (.branch (.branch (.keep edges6) (.larger 358 1334))
    (.larger 538 1914)))
    (.branch (.branch (.branch (.keep edges5) (.larger 2410 2410))
    (.larger 2410 2410))
    (.larger 2410 2410)))
    (.larger 1366 1478))
    (.larger 2566 2678))
    (.larger 2586 2778))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 3, 4]) (.cut 1 0 [1, 3, 4])) (.larger 2910 2910))
    (.branch (.branch (.cut 1 0 [1, 3, 4]) (.larger 358 1334)) (.larger 434 434)))
    (.branch (.branch (.branch (.keep edges4) (.larger 366 1454))
    (.larger 2910 2910))
    (.larger 586 2154))))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 298 714)))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 358 1334)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 366 1454)) (.larger 566 2054))
    (.larger 586 2154)))
    (.larger 1358 1358))
    (.larger 2558 2558)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 358 1334)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 366 1454)) (.larger 2910 2910))
    (.larger 586 2154)))
    (.larger 1366 1478))
    (.larger 2910 2910))
    (.larger 2586 2778)))
    (.larger 2910 2910)))
    (.larger 2910 2910))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.larger 1478 1366)) (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 978 1346)) (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 978 1346)))
    (.larger 978 1346))
    (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.larger 346 954)) (.larger 566 2054))
    (.larger 586 2154)))
    (.larger 1478 1366)))
    (.larger 1478 1366))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 978 1346)) (.branch (.keep edges65) (.larger 978 1346)))
    (.larger 978 1346))
    (.branch (.branch (.branch (.keep edges64) (.larger 366 1454))
    (.larger 566 2054))
    (.larger 586 2154)))
    (.larger 1478 1366))
    (.larger 2566 2678))
    (.larger 2586 2778)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.larger 1478 1366)) (.larger 2910 2910))
    (.larger 1478 1366))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 978 1346)) (.larger 2910 2910))
    (.larger 978 1346))
    (.branch (.branch (.branch (.keep edges305) .full)
    .full)
    .full))
    (.larger 1478 1366))
    (.larger 2910 2910))
    (.larger 2586 2778)))))
    (.larger 2910 2910))
    (.larger 2910 2910))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 298 714)))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 238 1294)) (.larger 434 434)))
    (.branch (.branch (.branch (.keep edges3) (.larger 242 1394))
    (.larger 566 2054))
    (.larger 586 2154))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 298 714)))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.larger 566 2054))
    (.larger 586 2154)))
    (.larger 1298 738)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 294 214)))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.larger 566 2054))
    (.larger 586 2154)))
    (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 738 1298)) (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 738 1298)))
    (.larger 714 298))
    (.branch (.branch (.branch (.keep edges63) (.larger 242 1394))
    (.larger 566 2054))
    (.larger 586 2154))))
    (.larger 2558 2558)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 242 1394)) (.larger 566 2054))
    (.larger 586 2154)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 742 1398)) (.branch (.keep edges62) (.larger 742 1398)))
    (.branch (.branch (.keep edges61) (.larger 742 1398))
    (.branch (.keep edges304) .full)))
    (.larger 742 1398)))
    (.larger 2566 2678))
    (.larger 2586 2778)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 1398 742)) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 1398 742))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.larger 898 722))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 2430 2430)) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.larger 1398 742))
    (.larger 2558 2558)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges60))
    (.larger 898 722))
    (.branch (.branch (.keep edges59) (.larger 898 722))
    (.larger 558 1934)))
    (.branch (.branch (.branch (.keep edges58) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 1398 742))
    (.larger 2566 2678))
    (.larger 2586 2778)))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 2410 2410)))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)) (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)) (.larger 2430 2430)))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2558 2558)) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2558 2558)) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.larger 2430 2430))
    (.larger 2558 2558))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.larger 2430 2430))
    (.larger 2430 2430))))
    (.larger 2910 2910))
    (.larger 2586 2778)))
    (.larger 2430 2430))
    (.larger 2910 2910)))
    (.larger 2910 2910))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 298 714)))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 238 1294)) (.larger 538 1914)))
    (.branch (.branch (.branch (.keep edges57) (.larger 242 1394))
    (.larger 566 2054))
    (.larger 586 2154))))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 298 714)))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 334 334)) (.larger 538 1914)))
    (.branch (.branch (.branch (.keep edges56) (.keep edges303))
    (.larger 566 2054))
    (.larger 586 2154)))
    (.larger 2054 566)))
    (.larger 2678 2566))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.keep edges55))
    (.branch (.cut 2 0 [2, 4]) (.larger 298 714)))
    (.branch (.branch (.keep edges54) (.keep edges302))
    (.larger 538 1914)))
    (.branch (.branch (.branch (.keep edges53) (.keep edges301))
    (.larger 566 2054))
    (.larger 586 2154)))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.larger 742 1398)) (.branch (.cut 2 0 [2, 4]) .full))
    (.branch (.branch (.keep edges300) .full)
    .full))
    (.branch (.branch (.branch (.keep edges299) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.larger 2566 2678)) (.branch (.cut 2 0 [2, 4]) .full))
    (.larger 2678 2566))
    (.branch (.branch (.branch (.keep edges298) .full)
    .full)
    .full))
    (.larger 2566 2678)))
    (.larger 2586 2778))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 198 694)))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 238 1294)) (.larger 434 434)))
    (.branch (.branch (.branch (.keep edges52) (.larger 242 1394))
    (.branch (.keep edges297) .full))
    (.larger 586 2154))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.larger 586 2154)))
    (.larger 1298 738)))
    (.larger 2678 2566))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.larger 586 2154)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 742 1398)) (.branch (.keep edges296) .full))
    (.branch (.branch (.keep edges295) .full)
    .full))
    (.branch (.branch (.branch (.keep edges294) .full)
    .full)
    .full)))
    (.larger 2566 2678))
    (.larger 2586 2778)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.larger 898 722))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges293) .full)
    .full)
    .full)))
    (.larger 1398 742))
    (.larger 2678 2566))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges292))
    (.larger 898 722))
    (.branch (.branch (.keep edges291) .full)
    .full))
    (.branch (.branch (.branch (.keep edges290) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.larger 2566 2678))
    (.larger 2586 2778)))))
    (.larger 2778 2586))
    (.larger 2910 2910))
    (.larger 2778 2586))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) (.larger 198 694)))
    (.branch (.branch (.keep edges2) (.larger 238 1294))
    (.branch (.keep edges51) (.larger 558 1934))))
    (.branch (.branch (.branch (.keep edges1) (.larger 242 1394))
    (.branch (.keep edges50) (.larger 566 2054)))
    (.branch (.branch (.keep edges49) (.larger 586 2154))
    (.larger 586 2154)))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 566 2054)))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 586 2154)) (.larger 586 2154))))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.larger 1298 738)) (.larger 1298 738))
    (.branch (.branch (.keep edges48) (.larger 238 1294))
    (.larger 1298 738)))
    (.larger 1298 738))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 566 2054)))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 586 2154)) (.larger 586 2154))))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges47))
    (.branch (.keep edges46) (.larger 738 1298)))
    (.branch (.branch (.keep edges45) (.larger 738 1298))
    (.branch (.keep edges289) .full)))
    (.branch (.branch (.branch (.keep edges44) (.larger 242 1394))
    (.branch (.keep edges288) .full))
    (.branch (.branch (.keep edges287) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2538 2538)) (.larger 2538 2538))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2538 2538)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2558 2558))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 566 2054)))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 586 2154)) (.larger 586 2154))))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 742 1398)) (.branch (.keep edges43) (.larger 742 1398)))
    (.branch (.branch (.keep edges42) (.larger 742 1398))
    (.branch (.keep edges286) .full)))
    (.branch (.branch (.branch (.keep edges41) (.larger 742 1398))
    (.branch (.keep edges285) .full))
    (.branch (.branch (.keep edges284) .full)
    .full))))
    (.larger 2542 2638))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2586 2778))
    (.larger 2586 2778))))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.larger 1398 742)) (.larger 1398 742))
    (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 1398 742)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges40))
    (.branch (.keep edges39) (.larger 898 722)))
    (.branch (.branch (.keep edges38) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges283))
    (.larger 898 722))
    (.branch (.branch (.keep edges282) .full)
    .full))
    (.larger 2430 2430)))
    (.larger 2538 2538)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges37))
    (.branch (.keep edges36) (.larger 898 722)))
    (.branch (.branch (.keep edges35) (.keep edges281))
    (.larger 538 1914)))
    (.branch (.branch (.branch (.keep edges34) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 722 898)) (.larger 898 722))
    (.branch (.branch (.keep edges280) .full)
    .full))
    (.branch (.branch (.branch (.keep edges279) .full)
    .full)
    .full)))
    (.larger 2542 2638))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges278))
    (.branch (.keep edges277) .full))
    (.branch (.branch (.keep edges276) .full)
    .full))
    (.branch (.branch (.branch (.keep edges275) .full)
    .full)
    .full))
    (.larger 2586 2778))
    (.larger 2586 2778))))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 698 698)))
    (.larger 2430 2430))
    (.larger 2430 2430))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)) (.larger 2430 2430)))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.larger 2430 2430))
    (.larger 2558 2558))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.larger 2430 2430))
    (.larger 2430 2430))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.larger 2430 2430)))
    (.larger 2566 2678)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full)))
    (.larger 2586 2778))
    (.larger 2586 2778))))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges33) (.keep edges274)))
    (.branch (.branch (.keep edges32) (.keep edges273))
    (.branch (.keep edges272) .full)))
    (.branch (.branch (.branch (.keep edges31) (.keep edges271))
    (.branch (.keep edges270) .full))
    (.branch (.branch (.keep edges269) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2638 2542)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges268))
    (.branch (.keep edges267) .full))
    (.branch (.branch (.keep edges266) .full)
    .full))
    (.branch (.branch (.branch (.keep edges265) .full)
    .full)
    .full)))
    (.larger 2638 2542)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges264))
    (.branch (.keep edges263) .full))
    (.branch (.branch (.keep edges262) .full)
    .full))
    (.branch (.branch (.branch (.keep edges261) .full)
    .full)
    .full)))
    (.larger 2542 2638))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.larger 2586 2778))
    (.larger 2586 2778))))
    (.larger 2758 2582))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 2410 2410)))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 738 1298)) (.larger 2430 2430)))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.larger 2430 2430))
    (.larger 2558 2558))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 558 1934))))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 742 1398)) (.larger 2430 2430))
    (.larger 2430 2430))))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full)))
    (.larger 2586 2778))
    (.larger 2586 2778))))
    (.larger 2430 2430))
    (.larger 2910 2910))
    (.larger 2910 2910)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.larger 2826 2826)) (.branch (.cut 2 0 [2, 4]) (.cut 2 0 [2, 3, 4])))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.keep edges30) (.keep edges260))
    (.branch (.keep edges259) .full))
    (.branch (.branch (.keep edges258) .full)
    .full))))
    (.larger 2826 2826))
    (.larger 2826 2826))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])))
    (.branch (.branch (.keep edges29) (.keep edges257))
    (.branch (.keep edges256) .full)))
    (.branch (.branch (.branch (.keep edges28) (.keep edges255))
    (.branch (.keep edges254) .full))
    (.branch (.branch (.keep edges253) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2826 2826)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2826 2826)))
    (.larger 2826 2826))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.branch (.branch (.keep edges252) .full)
    .full))
    (.branch (.branch (.branch (.keep edges251) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.branch (.branch (.keep edges250) .full)
    .full))
    (.branch (.branch (.branch (.keep edges249) .full)
    .full)
    .full))
    (.larger 1398 742)))
    (.larger 2826 2826))
    (.larger 2826 2826))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges27) (.keep edges248)))
    (.branch (.branch (.keep edges26) (.keep edges247))
    (.branch (.keep edges246) .full)))
    (.branch (.branch (.branch (.keep edges25) (.keep edges245))
    (.branch (.keep edges244) .full))
    (.branch (.branch (.keep edges243) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges242))
    (.branch (.keep edges241) .full))
    (.branch (.branch (.keep edges240) .full)
    .full))
    (.branch (.branch (.branch (.keep edges239) .full)
    .full)
    .full))))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2826 2826)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2826 2826))
    (.larger 2826 2826))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges238) .full))
    (.branch (.branch (.keep edges237) .full)
    .full))
    (.branch (.branch (.branch (.keep edges236) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges235))
    (.branch (.keep edges234) .full))
    (.branch (.branch (.keep edges233) .full)
    .full))
    (.branch (.branch (.branch (.keep edges232) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges231))
    (.branch (.keep edges230) .full))
    (.branch (.branch (.keep edges229) .full)
    .full))
    (.branch (.branch (.branch (.keep edges228) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.larger 2826 2826))
    (.larger 2826 2826))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges227) .full))
    (.branch (.branch (.keep edges226) .full)
    .full))
    (.branch (.branch (.branch (.keep edges225) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.larger 2826 2826)))
    (.larger 2758 2582))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges24) (.keep edges224)))
    (.branch (.branch (.keep edges23) (.keep edges223))
    (.branch (.keep edges222) .full)))
    (.branch (.branch (.branch (.keep edges22) (.keep edges221))
    (.branch (.keep edges220) .full))
    (.branch (.branch (.keep edges219) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges218))
    (.branch (.keep edges217) .full))
    (.branch (.branch (.keep edges216) .full)
    .full))
    (.branch (.branch (.branch (.keep edges215) .full)
    .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2826 2826)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.larger 2826 2826))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2826 2826))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges214))
    (.branch (.keep edges213) .full))
    (.branch (.branch (.keep edges212) .full)
    .full))
    (.branch (.branch (.branch (.keep edges211) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.larger 2566 2678)))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.larger 2410 2410))
    (.larger 2410 2410))
    (.larger 2410 2410)))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges210))
    (.larger 2410 2410))
    (.branch (.branch (.keep edges209) .full)
    .full))
    (.larger 2410 2410))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges208))
    (.branch (.keep edges207) .full))
    (.branch (.branch (.keep edges206) .full)
    .full))
    (.larger 2410 2410))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges205))
    (.branch (.keep edges204) .full))
    (.branch (.branch (.keep edges203) .full)
    .full))
    (.branch (.branch (.branch (.keep edges202) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.larger 2826 2826))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.larger 2910 2910))
    (.branch (.branch (.keep edges201) .full)
    .full))
    (.branch (.branch (.branch (.keep edges200) .full)
    .full)
    .full)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.larger 2910 2910))
    (.larger 2826 2826)))
    (.larger 2910 2910)))
    (.larger 2910 2910)))
    (.larger 2826 2826)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.keep edges21) (.keep edges199))
    (.branch (.keep edges198) .full))
    (.branch (.branch (.keep edges197) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.keep edges196) .full)
    .full)
    .full))))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges195))
    (.branch (.keep edges194) .full))
    (.branch (.branch (.keep edges193) .full)
    .full))
    (.branch (.branch (.branch (.keep edges192) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.larger 2566 2678)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.larger 2586 2778))
    (.larger 2586 2778))))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.larger 2430 2430))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full)))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges191))
    (.branch (.keep edges190) .full))
    (.branch (.branch (.keep edges189) .full)
    .full))
    (.branch (.branch (.branch (.keep edges188) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)))))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.larger 2430 2430))
    (.larger 2430 2430))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full))
    (.larger 2430 2430))
    (.larger 2558 2558))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full)))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.larger 2430 2430)) (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full) .full))
    (.larger 2566 2678)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.branch (.cut 0 3 [0, 1, 2]) .full))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full) .full))
    (.larger 2586 2778))
    (.larger 2586 2778))))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges187) .full))
    (.branch (.branch (.keep edges186) .full)
    .full))
    (.branch (.branch (.branch (.keep edges185) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full)))
    (.larger 2766 2702)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2910 2910))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) (.cut 0 3 [0, 1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full))
    (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full) .full)
    .full))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 3 [0, 1, 2]) .full) .full) .full)
    .full)
    .full)
    .full)))
    (.larger 2430 2430))
    (.larger 2910 2910))))
    (.larger 2430 2430))
    (.larger 2926 2926))))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1]) (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 4]) (.larger 2830 2830)) (.larger 2910 2910))
    (.branch (.branch (.cut 1 0 [1, 4]) (.larger 2830 2830)) (.branch (.cut 1 0 [1, 2, 4]) .full)))
    (.branch (.branch (.branch (.keep edges20) (.larger 2830 2830))
    (.larger 2910 2910))
    (.branch (.branch (.keep edges184) .full)
    .full))))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2910 2910))
    (.larger 2910 2910))
    (.larger 2910 2910)))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full)))
    (.branch (.branch (.branch (.keep edges19) (.keep edges183))
    (.branch (.keep edges182) .full))
    (.branch (.branch (.keep edges181) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.larger 2690 2690)) (.branch (.cut 1 0 [1, 2, 4]) (.larger 2690 2690)))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full)))
    (.branch (.branch (.branch (.keep edges18) (.larger 2690 2690))
    (.branch (.keep edges180) .full))
    (.branch (.branch (.keep edges179) .full)
    .full)))
    (.larger 2690 2690)))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) .full)))
    (.branch (.branch (.branch (.keep edges17) (.keep edges178))
    (.branch (.keep edges177) .full))
    (.branch (.branch (.keep edges176) .full)
    .full))))
    (.larger 2790 2710))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2710 2790)) (.larger 2790 2710))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2710 2790)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2710 2790)) (.larger 2790 2710))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.larger 2710 2790))
    (.larger 2790 2710)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.cut 1 0 [1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 1 0 [1, 2]) (.cut 1 0 [1, 2])) (.branch (.cut 1 0 [1, 2]) .full)))
    (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.cut 1 0 [1, 2])) (.larger 2910 2910))
    (.branch (.branch (.cut 1 0 [1, 2]) .full) .full))))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.larger 2710 2790))
    (.larger 2910 2910))
    (.larger 2910 2910)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges175) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges174) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges173) .full)
    .full)
    .full))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.larger 2710 2790)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges172) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.cut 2 0 [2, 3]) .full) .full) .full))
    (.larger 2690 2690)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges171) .full)
    .full)
    .full))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.larger 2710 2790))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.larger 2790 2710))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2710 2790))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges170) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges169) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges168) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full) .full)
    .full))
    (.larger 2710 2790)))
    (.larger 2710 2790))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full) .full)
    .full))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 4]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2710 2790)))
    (.larger 2910 2910)))
    (.larger 2910 2910)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 2830 2830)) (.branch (.cut 1 0 [1, 2, 3, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges167) .full)
    .full)
    .full)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges166) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.cut 1 0 [1, 2, 3, 4])) (.branch (.cut 1 0 [1, 2, 3, 4]) .full))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.branch (.branch (.branch (.keep edges165) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2910 2910))))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)))
    (.larger 2154 586))
    (.larger 2910 2910)))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.larger 2830 2830)) (.branch (.cut 2 0 [2, 4]) (.cut 2 0 [2, 3, 4])))
    (.branch (.branch (.keep edges16) (.larger 2830 2830))
    (.branch (.keep edges164) .full)))
    (.branch (.branch (.branch (.keep edges15) (.larger 2830 2830))
    (.branch (.keep edges163) .full))
    (.branch (.branch (.keep edges162) .full)
    .full))))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])))
    (.branch (.branch (.keep edges14) (.keep edges161))
    (.branch (.keep edges160) .full)))
    (.branch (.branch (.branch (.keep edges13) (.keep edges159))
    (.branch (.keep edges158) .full))
    (.branch (.branch (.keep edges157) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.branch (.branch (.keep edges156) .full)
    .full))
    (.branch (.branch (.branch (.keep edges155) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.branch (.branch (.keep edges154) .full)
    .full))
    (.branch (.branch (.branch (.keep edges153) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full)))
    (.larger 2830 2830))
    (.larger 2830 2830))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges12) (.keep edges152)))
    (.branch (.branch (.keep edges11) (.keep edges151))
    (.branch (.keep edges150) .full)))
    (.branch (.branch (.branch (.keep edges10) (.keep edges149))
    (.branch (.keep edges148) .full))
    (.branch (.branch (.keep edges147) .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges146))
    (.branch (.keep edges145) .full))
    (.branch (.branch (.keep edges144) .full)
    .full))
    (.branch (.branch (.branch (.keep edges143) .full)
    .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges142) .full))
    (.branch (.branch (.keep edges141) .full)
    .full))
    (.branch (.branch (.branch (.keep edges140) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges139))
    (.branch (.keep edges138) .full))
    (.branch (.branch (.keep edges137) .full)
    .full))
    (.branch (.branch (.branch (.keep edges136) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges135))
    (.branch (.keep edges134) .full))
    (.branch (.branch (.keep edges133) .full)
    .full))
    (.branch (.branch (.branch (.keep edges132) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.larger 2830 2830)))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges131) .full))
    (.branch (.branch (.keep edges130) .full)
    .full))
    (.branch (.branch (.branch (.keep edges129) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830)))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.larger 2910 2910))
    (.branch (.branch (.keep edges9) (.keep edges128))
    (.branch (.keep edges127) .full)))
    (.branch (.branch (.branch (.keep edges8) (.keep edges126))
    (.larger 2910 2910))
    (.branch (.branch (.keep edges125) .full)
    .full))))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges124))
    (.branch (.keep edges123) .full))
    (.branch (.branch (.keep edges122) .full)
    .full))
    (.branch (.branch (.branch (.keep edges121) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.larger 2910 2910))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.larger 2910 2910))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.branch (.cut 0 4 [0, 1, 2, 3]) .full)))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.larger 2830 2830)) (.larger 2910 2910))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2910 2910))
    (.larger 2910 2910))
    (.larger 2910 2910)))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.larger 2830 2830)) (.branch (.cut 2 0 [2, 4]) .full))
    (.branch (.branch (.keep edges120) .full)
    .full))
    (.branch (.branch (.branch (.keep edges119) .full)
    .full)
    .full)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.branch (.branch (.keep edges118) .full)
    .full))
    (.branch (.branch (.branch (.keep edges117) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.larger 2830 2830)) (.branch (.cut 2 0 [2, 3]) .full))
    (.branch (.branch (.cut 2 0 [2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 2 0 [2, 3]) .full) .full) .full))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges116) .full))
    (.branch (.branch (.keep edges115) .full)
    .full))
    (.branch (.branch (.branch (.keep edges114) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges113))
    (.branch (.keep edges112) .full))
    (.branch (.branch (.keep edges111) .full)
    .full))
    (.branch (.branch (.branch (.keep edges110) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 2830 2830)) (.branch (.keep edges109) .full))
    (.branch (.branch (.keep edges108) .full)
    .full))
    (.branch (.branch (.branch (.keep edges107) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges106) .full))
    (.branch (.branch (.keep edges105) .full)
    .full))
    (.branch (.branch (.branch (.keep edges104) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges103))
    (.branch (.keep edges102) .full))
    (.branch (.branch (.keep edges101) .full)
    .full))
    (.branch (.branch (.branch (.keep edges100) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges99))
    (.branch (.keep edges98) .full))
    (.branch (.branch (.keep edges97) .full)
    .full))
    (.branch (.branch (.branch (.keep edges96) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 2830 2830)) (.branch (.keep edges95) .full))
    (.branch (.branch (.keep edges94) .full)
    .full))
    (.branch (.branch (.branch (.keep edges93) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full)))
    (.larger 2910 2910))
    (.larger 2910 2910))))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 4]) .full))
    (.branch (.branch (.keep edges92) .full)
    .full))
    (.branch (.branch (.branch (.keep edges91) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 4]) .full))
    (.branch (.branch (.keep edges90) .full)
    .full))
    (.branch (.branch (.branch (.keep edges89) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.keep edges88))
    (.branch (.cut 2 0 [2, 4]) .full))
    (.branch (.branch (.keep edges87) .full)
    .full))
    (.branch (.branch (.branch (.keep edges86) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) .full) .full) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) (.keep edges85))
    (.branch (.cut 2 0 [2, 4]) .full))
    (.branch (.branch (.keep edges84) .full)
    .full))
    (.branch (.branch (.branch (.keep edges83) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) .full) .full) .full)
    .full)
    .full))
    (.larger 2710 2790))))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.cut 2 0 [2, 3, 4])) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.branch (.branch (.keep edges82) .full)
    .full))
    (.branch (.branch (.branch (.keep edges81) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.larger 2690 2690))
    (.larger 2710 2790)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges80) .full))
    (.branch (.branch (.keep edges79) .full)
    .full))
    (.branch (.branch (.branch (.keep edges78) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.larger 2710 2790)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.branch (.keep edges77) .full))
    (.branch (.branch (.keep edges76) .full)
    .full))
    (.branch (.branch (.branch (.keep edges75) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.cut 0 4 [0, 1, 2, 3])) (.branch (.cut 0 4 [0, 1, 2, 3]) .full))
    (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full))
    (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.larger 2710 2790)))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full)
    .full))
    (.larger 2790 2710)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full)
    .full))
    (.larger 2910 2910))
    (.larger 2910 2910))))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.larger 2426 2426)) (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)))
    (.larger 2426 2426))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full)
    .full))))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 4]) .full) .full) .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)))
    (.larger 2926 2926))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 0 4 [0, 1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full)))
    (.larger 2926 2926)))))
    (.branch (.branch (.branch (.branch (.cut 1 0 [1]) (.larger 2430 2430)) (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) (.larger 1490 1490)) (.larger 2170 1210))
    (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full))
    (.larger 1210 2170)))
    (.larger 2790 2710))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) (.larger 2710 2790)) (.larger 2790 2710))
    (.branch (.branch (.cut 1 0 [1, 2, 3]) .full) .full))
    (.larger 1210 2170))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.larger 2710 2790))
    (.larger 2790 2710)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.cut 1 0 [1, 2])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2]) (.cut 1 0 [1, 2])) (.branch (.cut 1 0 [1, 2]) .full))
    (.branch (.branch (.cut 1 0 [1, 2]) .full) .full))
    (.larger 2430 2430))
    (.larger 2710 2790))
    (.larger 2710 2790)))
    (.larger 2710 2790))
    (.larger 2430 2430))
    (.larger 2910 2910)))
    (.larger 2910 2910))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 1 0 [1, 2, 3]) .full) .full) .full)
    .full)
    .full)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full)
    .full))
    (.larger 2910 2910)))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) (.larger 2230 1830)) (.branch (.cut 2 0 [2, 3, 4]) .full))
    (.larger 1830 2230))
    (.larger 1830 2230)))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.larger 2830 2830)) (.branch (.cut 2 0 [2, 3]) .full))
    (.larger 1830 2230))
    (.larger 1830 2230))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges74))
    (.branch (.keep edges73) .full))
    (.larger 2430 2430))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 2830 2830)) (.branch (.keep edges72) .full))
    (.branch (.branch (.keep edges71) .full)
    .full))
    (.larger 2430 2430))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2830 2830))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) (.cut 3 0 [3, 4])) (.larger 2430 2430))
    (.larger 2430 2430))
    (.larger 2430 2430)))
    (.larger 2910 2910))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.keep edges70))
    (.branch (.keep edges69) .full))
    (.branch (.branch (.keep edges68) .full)
    .full))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) (.larger 2830 2830)) (.larger 2910 2910))
    (.branch (.branch (.keep edges67) .full)
    .full))
    (.branch (.branch (.branch (.keep edges66) .full)
    .full)
    .full))
    (.larger 2830 2830))
    (.larger 2830 2830))
    (.larger 2830 2830)))
    (.larger 2430 2430))
    (.larger 2910 2910))
    (.larger 2910 2910)))
    (.larger 2430 2430))
    (.larger 2830 2830))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.larger 2430 2430)) (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full)))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) (.branch (.branch (.branch (.branch (.cut 3 0 [3, 4]) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 4 0 [4]) .full) .full) .full) .full)
    .full)
    .full)
    .full))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full)
    .full)))
    (.larger 2430 2430))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2]) (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full))
    (.branch (.branch (.branch (.branch (.branch (.cut 2 0 [2, 3]) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.cut 3 0 [3]) .full) .full) .full) .full)
    .full)
    .full)
    .full))
    (.branch (.branch (.branch (.branch (.cut 2 0 [2]) .full) .full) .full) .full)))))))))

theorem checked : census.check [] slots = true := by decide +kernel

def catalogue : List (List Edge) :=
  [edges0,edges7,edges6,edges5,edges4,edges65,
   edges64,edges305,edges3,edges63,edges62,edges61,
   edges304,edges60,edges59,edges58,edges57,edges56,
   edges303,edges55,edges54,edges302,edges53,edges301,
   edges300,edges299,edges298,edges52,edges297,edges296,
   edges295,edges294,edges293,edges292,edges291,edges290,
   edges2,edges51,edges1,edges50,edges49,edges48,
   edges47,edges46,edges45,edges289,edges44,edges288,
   edges287,edges43,edges42,edges286,edges41,edges285,
   edges284,edges40,edges39,edges38,edges283,edges282,
   edges37,edges36,edges35,edges281,edges34,edges280,
   edges279,edges278,edges277,edges276,edges275,edges33,
   edges274,edges32,edges273,edges272,edges31,edges271,
   edges270,edges269,edges268,edges267,edges266,edges265,
   edges264,edges263,edges262,edges261,edges30,edges260,
   edges259,edges258,edges29,edges257,edges256,edges28,
   edges255,edges254,edges253,edges252,edges251,edges250,
   edges249,edges27,edges248,edges26,edges247,edges246,
   edges25,edges245,edges244,edges243,edges242,edges241,
   edges240,edges239,edges238,edges237,edges236,edges235,
   edges234,edges233,edges232,edges231,edges230,edges229,
   edges228,edges227,edges226,edges225,edges24,edges224,
   edges23,edges223,edges222,edges22,edges221,edges220,
   edges219,edges218,edges217,edges216,edges215,edges214,
   edges213,edges212,edges211,edges210,edges209,edges208,
   edges207,edges206,edges205,edges204,edges203,edges202,
   edges201,edges200,edges21,edges199,edges198,edges197,
   edges196,edges195,edges194,edges193,edges192,edges191,
   edges190,edges189,edges188,edges187,edges186,edges185,
   edges20,edges184,edges19,edges183,edges182,edges181,
   edges18,edges180,edges179,edges17,edges178,edges177,
   edges176,edges175,edges174,edges173,edges172,edges171,
   edges170,edges169,edges168,edges167,edges166,edges165,
   edges16,edges164,edges15,edges163,edges162,edges14,
   edges161,edges160,edges13,edges159,edges158,edges157,
   edges156,edges155,edges154,edges153,edges12,edges152,
   edges11,edges151,edges150,edges10,edges149,edges148,
   edges147,edges146,edges145,edges144,edges143,edges142,
   edges141,edges140,edges139,edges138,edges137,edges136,
   edges135,edges134,edges133,edges132,edges131,edges130,
   edges129,edges9,edges128,edges127,edges8,edges126,
   edges125,edges124,edges123,edges122,edges121,edges120,
   edges119,edges118,edges117,edges116,edges115,edges114,
   edges113,edges112,edges111,edges110,edges109,edges108,
   edges107,edges106,edges105,edges104,edges103,edges102,
   edges101,edges100,edges99,edges98,edges97,edges96,
   edges95,edges94,edges93,edges92,edges91,edges90,
   edges89,edges88,edges87,edges86,edges85,edges84,
   edges83,edges82,edges81,edges80,edges79,edges78,
   edges77,edges76,edges75,edges74,edges73,edges72,
   edges71,edges70,edges69,edges68,edges67,edges66]

theorem extracted : census.reps = catalogue := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
