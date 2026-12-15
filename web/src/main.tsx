import { StrictMode } from 'react'
import { createRoot } from 'react-dom/client'
import 'katex/dist/katex.min.css'
import '@fontsource-variable/geist'
import '@fontsource-variable/geist-mono'
import './index.css'
import './styles/edition.css'
import './styles/graphite.css'
import './styles/workbench.css'
import './styles/research.css'
import './styles/playground.css'
import './styles/sections.css'
import './styles/interaction.css'
import './styles/pages.css'
import './styles/overview.css'
import './styles/introduction.css'
import './styles/home-motion.css'
import './styles/chapters.css'
import './styles/menu.css'
import './styles/vermilion-identity.css'
import App from './app/App'
import { startUpdates } from './lib/live'

startUpdates()
createRoot(document.getElementById('root')!).render(
  <StrictMode>
    <App />
  </StrictMode>,
)
